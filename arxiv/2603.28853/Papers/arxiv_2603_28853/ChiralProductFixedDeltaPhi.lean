module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2603_28853.ChiralProduct
public import Papers.arxiv_2603_28853.ChiralProductLimits
public import Papers.arxiv_2603_28853.ClassicalMeasures
public import Papers.arxiv_2603_28853.Defs
public import Papers.arxiv_2603_28853.GFFLimits
public import Papers.arxiv_2603_28853.RateFunctions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Measure.Real

/-!
# Chiral Product Heavy Limits: Fixed-$\Delta_\phi$ ($L \to \infty$) and Exact Rate Functions

Formalizes the fixed-$\Delta_\phi$ ($L \to \infty$) heavy-limit results and exact
finite-$\Delta_\phi$ rate functions of Section 4.2 (`\label{chiralproduct}`, `main.tex:1460-1496`)
of Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean axioms:

1. Exact rate function `chiralExactRateFn`, self-dual density `chiralExactSigma`, and convergence
   of the fixed-$L$ dynamical free energy density (`chiralFixedL_dynFreeEnergyRegX_tendsto`).
2. Truncated coherent-state prediction `chiralCohStateApprox`, `chiralCohRateFn`, and a
   counterexample (`chiralExactRateFn_paper_truncation_counterexample`) showing strict
   disagreement with the true fixed-$\Delta_\phi$ ($L \to \infty$) limit `chiralExactRateFn`.
3. Chernoff concentration tail bound and weak convergence of the fixed-$\Delta_\phi$ rescaled
   OPE measures to the Type 0 Dirac measure `nuZero`
   (`chiralFixedDeltaPhi_rescaledMeasure_tendsto`).
-/

public section

namespace Papers.arxiv_2603_28853

open Complex Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

private lemma abs_inv_log_sub_le' {Δ a y B C : ℝ} (hΔ : 0 < Δ) (hy : 0 < y) (hB : 0 < B)
    (hC : 1 ≤ C) (hlo : B ^ a / C ≤ y) (hhi : y ≤ C * B ^ a) :
    |Δ⁻¹ * Real.log y - (a / Δ) * Real.log B| ≤ Real.log C / Δ := by
  have hl1 := (Real.log_le_log (by positivity) hlo).trans_eq'
    (by rw [Real.log_div (by positivity) (by linarith), Real.log_rpow hB])
  have hl2 := (Real.log_le_log hy hhi).trans_eq
    (by rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow hB])
  have h1 := mul_le_mul_of_nonneg_left hl1 (inv_nonneg.mpr hΔ.le)
  have h2 := mul_le_mul_of_nonneg_left hl2 (inv_nonneg.mpr hΔ.le)
  rw [abs_le, div_eq_mul_inv a Δ, div_eq_mul_inv (Real.log C) Δ]; constructor <;> linarith

private lemma tendsto_dynFreeEnergyRegX_of_bound' (H : HeavyingSequence) (g : C(R2, ℝ))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hle : ∀ n x, |(H.corr n).dynFreeEnergy x - g x| ≤ b n) :
    Tendsto ((dynFreeEnergyRegX H.dim).regulatedSeq H.corr) atTop (𝓝 g) := by
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K _ ↦ ?_
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn x _
  rw [Real.dist_eq, Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map, ContinuousMap.coe_mk,
    abs_sub_comm]; exact (hle n x).trans_lt hn

private lemma tendsto_log_linear_div_nat' (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun L : ℕ ↦ Real.log (a * (L : ℝ) + b) / (L : ℝ)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun L : ℕ ↦ a * (L : ℝ) + b) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun L : ℕ ↦ Real.log (a * (L : ℝ) + b) / (a * (L : ℝ) + b)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp hlin).congr fun L ↦ by
      simp [Real.rpow_one]
  have h2 : Tendsto (fun L : ℕ ↦ (a * (L : ℝ) + b) / (L : ℝ)) atTop (𝓝 a) :=
    (by simpa using (tendsto_const_nhds (x := a)).add ((tendsto_inv_atTop_zero.comp
      tendsto_natCast_atTop_atTop).const_mul b) : Tendsto (fun L : ℕ ↦ a + b * (L : ℝ)⁻¹) atTop
      (𝓝 a)).congr' <| (eventually_ge_atTop 1).mono fun L hL ↦ by
      have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
      dsimp; field_simp [hL0]
  simpa only [zero_mul] using (h1.mul h2).congr' <|
    (hlin.eventually_gt_atTop 0).mono fun L hL ↦ by field_simp [hL.ne']

/-! ### 2. Exact fixed-$\Delta_\phi$ rate function, fixed-$L$ rate limit, truncation, and Type 0 -/

/-- Exact fixed-$\Delta_\phi$ self-dual free energy density
$\sigma_{\mathcal{H}}(\Delta_\phi) = \frac{4}{\Delta_\phi} \log(2 + 2^{-\Delta_\phi/2})$. -/
noncomputable def chiralExactSigma (Δφ : ℝ) : ℝ :=
  (4 / Δφ) * Real.log (2 + (2 : ℝ) ^ (-(Δφ / 2)))

theorem chiralExactSigma_def (Δφ : ℝ) :
    chiralExactSigma Δφ = (4 / Δφ) * Real.log (2 + (2 : ℝ) ^ (-(Δφ / 2))) := by rfl

/-- Exact fixed-$\Delta_\phi$ dynamical free energy rate function
$\lambda_{\mathcal{H},\mathrm{exact}}^{(\Delta_\phi)}(\boldsymbol{x})$. -/
noncomputable def chiralExactRateFn (Δφ : ℝ) (x : R2) : ℝ :=
  (2 / Δφ) *
    (Real.log ((1 + zOfX (x 0) ^ (Δφ / 2) + Real.exp (Δφ * x 0 / 2)) /
        (2 + (2 : ℝ) ^ (-(Δφ / 2)))) +
      Real.log ((1 + zOfX (x 1) ^ (Δφ / 2) + Real.exp (Δφ * x 1 / 2)) /
        (2 + (2 : ℝ) ^ (-(Δφ / 2)))))

theorem chiralExactRateFn_def (Δφ : ℝ) (x : R2) :
    chiralExactRateFn Δφ x =
      (2 / Δφ) *
        (Real.log ((1 + zOfX (x 0) ^ (Δφ / 2) + Real.exp (Δφ * x 0 / 2)) /
            (2 + (2 : ℝ) ^ (-(Δφ / 2)))) +
          Real.log ((1 + zOfX (x 1) ^ (Δφ / 2) + Real.exp (Δφ * x 1 / 2)) /
            (2 + (2 : ℝ) ^ (-(Δφ / 2))))) := by rfl

private lemma chiralExactQ_pos (Δφ t : ℝ) :
    0 < (1 + zOfX t ^ (Δφ / 2) + Real.exp (Δφ * t / 2)) / (2 + (2 : ℝ) ^ (-(Δφ / 2))) := by
  have := zOfX_pos t; positivity

@[simp] theorem chiralExactRateFn_zero (Δφ : ℝ) : chiralExactRateFn Δφ 0 = 0 := by
  have h12 : (1 / 2 : ℝ) ^ (Δφ / 2) = (2 : ℝ) ^ (-(Δφ / 2)) := by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
  have hne : 2 + (2 : ℝ) ^ (-(Δφ / 2)) ≠ 0 := by positivity
  rw [chiralExactRateFn_def]
  simp only [PiLp.zero_apply, zOfX_zero, mul_zero, zero_div, Real.exp_zero, h12]
  rw [show 1 + (2 : ℝ) ^ (-(Δφ / 2)) + 1 = 2 + (2 : ℝ) ^ (-(Δφ / 2)) by ring,
    div_self hne, Real.log_one, add_zero, mul_zero]

theorem continuous_chiralExactRateFn (Δφ : ℝ) : Continuous (chiralExactRateFn Δφ) := by
  have hz : Continuous zOfX := (funext zOfX_apply).symm ▸ Real.continuous_exp.div
    (continuous_const.add Real.continuous_exp) fun t ↦ (add_pos one_pos (Real.exp_pos t)).ne'
  have hc (i : Fin 2) : Continuous (fun x : R2 ↦ x i) := PiLp.continuous_apply 2 _ i
  have hterm (i : Fin 2) : Continuous (fun x : R2 ↦
      Real.log ((1 + zOfX (x i) ^ (Δφ / 2) + Real.exp (Δφ * x i / 2)) /
        (2 + (2 : ℝ) ^ (-(Δφ / 2))))) :=
    (((continuous_const.add ((hz.comp (hc i)).rpow_const fun _ ↦
      Or.inl (zOfX_pos _).ne')).add (Real.continuous_exp.comp
      (((hc i).const_mul Δφ).div_const 2))).div_const _).log
      fun x ↦ (chiralExactQ_pos Δφ (x i)).ne'
  exact ((hterm 0).add (hterm 1)).const_mul (2 / Δφ)

private lemma chiralFactor_zOfX_div_selfDual_bounds (L : ℕ) (Δφ t : ℝ) :
    let Q := (1 + zOfX t ^ (Δφ / 2) + Real.exp (Δφ * t / 2)) / (2 + (2 : ℝ) ^ (-(Δφ / 2)))
    ((L + 1 : ℝ) ^ 2)⁻¹ * Q ^ (2 * L) ≤
        chiralFactor L Δφ (zOfX t) / chiralFactor L Δφ (1 / 2) ∧
      chiralFactor L Δφ (zOfX t) / chiralFactor L Δφ (1 / 2) ≤
        (L + 1 : ℝ) ^ 2 * Q ^ (2 * L) := by
  intro Q
  obtain ⟨hlo_num, hhi_num⟩ := chiralFactor_zOfX_bounds L Δφ t
  obtain ⟨hlo_den, hhi_den⟩ := chiralFactor_trinomial_bounds L Δφ
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
  have hsd : 1 + (1 / 2 : ℝ) ^ (Δφ / 2) + ((1 / 2 : ℝ) / (1 - 1 / 2)) ^ (Δφ / 2) =
      2 + (2 : ℝ) ^ (-(Δφ / 2)) := by
    rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.one_rpow,
      one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; ring
  rw [hsd] at hlo_den hhi_den
  have hden_pos : 0 < chiralFactor L Δφ (1 / 2) :=
    chiralFactor_pos L Δφ ⟨by norm_num, by norm_num⟩
  have hB0_pos : 0 < 2 + (2 : ℝ) ^ (-(Δφ / 2)) := by positivity
  have hB_nn : 0 ≤ 1 + zOfX t ^ (Δφ / 2) + Real.exp (Δφ * t / 2) := by
    have := zOfX_pos t; positivity
  have hL1_ne : (L + 1 : ℝ) ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · calc ((L + 1 : ℝ) ^ 2)⁻¹ * Q ^ (2 * L)
        = (((L + 1 : ℝ) ^ 2)⁻¹ * (1 + zOfX t ^ (Δφ / 2) + Real.exp (Δφ * t / 2)) ^ (2 * L)) /
            (2 + (2 : ℝ) ^ (-(Δφ / 2))) ^ (2 * L) := by
          dsimp [Q]; rw [div_pow]; field_simp [hL1_ne, hB0_pos.ne']
      _ ≤ chiralFactor L Δφ (zOfX t) / chiralFactor L Δφ (1 / 2) :=
          div_le_div₀ (chiralFactor_pos L Δφ (zOfX_mem_Ioo t)).le
            hlo_num hden_pos hhi_den
  · calc chiralFactor L Δφ (zOfX t) / chiralFactor L Δφ (1 / 2)
        ≤ (1 + zOfX t ^ (Δφ / 2) + Real.exp (Δφ * t / 2)) ^ (2 * L) /
            (((L + 1 : ℝ) ^ 2)⁻¹ * (2 + (2 : ℝ) ^ (-(Δφ / 2))) ^ (2 * L)) :=
          div_le_div₀ (pow_nonneg hB_nn _) hhi_num (by positivity) hlo_den
      _ = (L + 1 : ℝ) ^ 2 * Q ^ (2 * L) := by
          dsimp [Q]; rw [div_pow]; field_simp [hL1_ne, hB0_pos.ne']

/-- Explicit non-asymptotic uniform rate error bound for fixed $\Delta_\phi > 0$ and $L \ge 1$. -/
theorem abs_chiralProductCrossingCorrelator_dynFreeEnergy_sub_exact_le
    (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ) (x : R2) :
    |(chiralProductCrossingCorrelator L hL (Δφ := Δφ) hΔφ).dynFreeEnergy x -
        chiralExactRateFn Δφ x| ≤
      4 * Real.log (L + 1 : ℝ) / ((L : ℝ) * Δφ) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  set Q₀ := (1 + zOfX (x 0) ^ (Δφ / 2) + Real.exp (Δφ * x 0 / 2)) / (2 + (2 : ℝ) ^ (-(Δφ / 2)))
  set Q₁ := (1 + zOfX (x 1) ^ (Δφ / 2) + Real.exp (Δφ * x 1 / 2)) / (2 + (2 : ℝ) ^ (-(Δφ / 2)))
  have hQ₀ : 0 < Q₀ := chiralExactQ_pos Δφ (x 0)
  have hQ₁ : 0 < Q₁ := chiralExactQ_pos Δφ (x 1)
  obtain ⟨hlo₀, hhi₀⟩ := chiralFactor_zOfX_div_selfDual_bounds L Δφ (x 0)
  obtain ⟨hlo₁, hhi₁⟩ := chiralFactor_zOfX_div_selfDual_bounds L Δφ (x 1)
  have heval_eq : (chiralProductCrossingCorrelator L hL (Δφ := Δφ) hΔφ).evalX x =
      (chiralFactor L Δφ (zOfX (x 0)) / chiralFactor L Δφ (1 / 2)) *
        (chiralFactor L Δφ (zOfX (x 1)) / chiralFactor L Δφ (1 / 2)) := by
    rw [chiralProductCrossingCorrelator_evalX, chiralProductCorrelator_apply,
      chiralProductCorrelator_apply]; ring
  have hlo : (Q₀ * Q₁) ^ ((2 * L : ℕ) : ℝ) / (L + 1 : ℝ) ^ 4 ≤
      (chiralProductCrossingCorrelator L hL (Δφ := Δφ) hΔφ).evalX x := by
    rw [heval_eq, Real.rpow_natCast, mul_pow]
    have hmul := mul_le_mul hlo₀ hlo₁
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (pow_nonneg hQ₁.le _))
      (div_nonneg (chiralFactor_pos L Δφ (zOfX_mem_Ioo _)).le
        (chiralFactor_pos L Δφ ⟨by norm_num, by norm_num⟩).le)
    refine le_trans ?_ hmul
    change (Q₀ ^ (2 * L) * Q₁ ^ (2 * L)) / (L + 1 : ℝ) ^ 4 ≤
      (((L + 1 : ℝ) ^ 2)⁻¹ * Q₀ ^ (2 * L)) * (((L + 1 : ℝ) ^ 2)⁻¹ * Q₁ ^ (2 * L))
    rw [show (L + 1 : ℝ) ^ 4 = (L + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ 2 by ring, div_eq_mul_inv,
      mul_inv, mul_mul_mul_comm]
    ring_nf; rfl
  have hhi : (chiralProductCrossingCorrelator L hL (Δφ := Δφ) hΔφ).evalX x ≤
      (L + 1 : ℝ) ^ 4 * (Q₀ * Q₁) ^ ((2 * L : ℕ) : ℝ) := by
    rw [heval_eq, Real.rpow_natCast, mul_pow]
    have hmul := mul_le_mul hhi₀ hhi₁
      (div_nonneg (chiralFactor_pos L Δφ (zOfX_mem_Ioo _)).le
        (chiralFactor_pos L Δφ ⟨by norm_num, by norm_num⟩).le) (by positivity)
    refine hmul.trans_eq ?_; ring
  have habs := abs_inv_log_sub_le' (a := ((2 * L : ℕ) : ℝ)) (mul_pos hLpos hΔφ)
    ((chiralProductCrossingCorrelator L hL (Δφ := Δφ) hΔφ).evalX_pos x) (mul_pos hQ₀ hQ₁)
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L + 1)) hlo hhi
  rw [show (((2 * L : ℕ) : ℝ) / ((L : ℝ) * Δφ)) = 2 / Δφ by
      push_cast; field_simp [hLpos.ne', hΔφ.ne'],
    Real.log_pow, Nat.cast_ofNat, Real.log_mul hQ₀.ne' hQ₁.ne'] at habs
  rwa [CrossingCorrelator.dynFreeEnergy_def, chiralExactRateFn_def]

/-- Non-asymptotic uniform gap between `chiralExactRateFn Δφ x` and
$\max(0, x_0) + \max(0, x_1)$. -/
theorem abs_chiralExactRateFn_sub_max_le {Δφ : ℝ} (hΔφ : 0 < Δφ) (x : R2) :
    |chiralExactRateFn Δφ x - (max 0 (x 0) + max 0 (x 1))| ≤ 4 * Real.log 3 / Δφ := by
  have h1d (t : ℝ) :
      |(2 / Δφ) * Real.log ((1 + zOfX t ^ (Δφ / 2) + Real.exp (Δφ * t / 2)) /
          (2 + (2 : ℝ) ^ (-(Δφ / 2)))) - max 0 t| ≤ 2 * Real.log 3 / Δφ := by
    set M := max 0 t
    have hz0 := zOfX_pos t
    have hzp : zOfX t ^ (Δφ / 2) ≤ 1 := Real.rpow_le_one hz0.le (zOfX_lt_one t).le (by positivity)
    have hBg : Real.exp (Δφ * M / 2) ≤ 1 + zOfX t ^ (Δφ / 2) + Real.exp (Δφ * t / 2) := by
      rcases le_total 0 t with ht | ht
      · dsimp [M]; rw [max_eq_right ht]; linarith [Real.rpow_nonneg hz0.le (Δφ / 2)]
      · dsimp [M]; rw [max_eq_left ht, mul_zero, zero_div, Real.exp_zero]
        linarith [Real.rpow_nonneg hz0.le (Δφ / 2), Real.exp_pos (Δφ * t / 2)]
    have hBl : 1 + zOfX t ^ (Δφ / 2) + Real.exp (Δφ * t / 2) ≤ 3 * Real.exp (Δφ * M / 2) := by
      have he1 : (1 : ℝ) ≤ Real.exp (Δφ * M / 2) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg hΔφ.le (le_max_left 0 t)) (by norm_num))
      have he2 : Real.exp (Δφ * t / 2) ≤ Real.exp (Δφ * M / 2) :=
        Real.exp_le_exp.mpr (by gcongr; exact le_max_right 0 t)
      linarith
    have hD2 : 2 ≤ 2 + (2 : ℝ) ^ (-(Δφ / 2)) := by
      linarith [Real.rpow_pos_of_pos two_pos (-(Δφ / 2))]
    have hD3 : 2 + (2 : ℝ) ^ (-(Δφ / 2)) ≤ 3 := by
      linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith : -(Δφ / 2) ≤ 0)]
    have hlo : Real.exp (Δφ * M / 2) ^ (1 : ℝ) / 3 ≤
        (1 + zOfX t ^ (Δφ / 2) + Real.exp (Δφ * t / 2)) / (2 + (2 : ℝ) ^ (-(Δφ / 2))) := by
      rw [Real.rpow_one]; exact div_le_div₀ (by positivity) hBg (by positivity) hD3
    have hhi : (1 + zOfX t ^ (Δφ / 2) + Real.exp (Δφ * t / 2)) /
          (2 + (2 : ℝ) ^ (-(Δφ / 2))) ≤ 3 * Real.exp (Δφ * M / 2) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact (div_le_div₀ (by positivity) hBl two_pos hD2).trans
        (by linarith [Real.exp_pos (Δφ * M / 2)])
    have habs := abs_inv_log_sub_le' (div_pos hΔφ two_pos) (chiralExactQ_pos Δφ t)
      (Real.exp_pos _) (by norm_num : (1 : ℝ) ≤ 3) hlo hhi
    rwa [Real.log_exp, inv_div, one_div, inv_div,
      show 2 / Δφ * (Δφ * M / 2) = M by field_simp [hΔφ.ne'],
      div_div_eq_mul_div, mul_comm (Real.log 3) 2] at habs
  rw [chiralExactRateFn_def, mul_add]
  have htri := abs_add_le
    ((2 / Δφ) * Real.log ((1 + zOfX (x 0) ^ (Δφ / 2) + Real.exp (Δφ * x 0 / 2)) /
      (2 + (2 : ℝ) ^ (-(Δφ / 2)))) - max 0 (x 0))
    ((2 / Δφ) * Real.log ((1 + zOfX (x 1) ^ (Δφ / 2) + Real.exp (Δφ * x 1 / 2)) /
      (2 + (2 : ℝ) ^ (-(Δφ / 2)))) - max 0 (x 1))
  have hsum_eq :
      ((2 / Δφ) * Real.log ((1 + zOfX (x 0) ^ (Δφ / 2) + Real.exp (Δφ * x 0 / 2)) /
        (2 + (2 : ℝ) ^ (-(Δφ / 2)))) - max 0 (x 0)) +
      ((2 / Δφ) * Real.log ((1 + zOfX (x 1) ^ (Δφ / 2) + Real.exp (Δφ * x 1 / 2)) /
        (2 + (2 : ℝ) ^ (-(Δφ / 2)))) - max 0 (x 1)) =
      (2 / Δφ * Real.log ((1 + zOfX (x 0) ^ (Δφ / 2) + Real.exp (Δφ * x 0 / 2)) /
        (2 + (2 : ℝ) ^ (-(Δφ / 2)))) +
       2 / Δφ * Real.log ((1 + zOfX (x 1) ^ (Δφ / 2) + Real.exp (Δφ * x 1 / 2)) /
        (2 + (2 : ℝ) ^ (-(Δφ / 2))))) - (max 0 (x 0) + max 0 (x 1)) := by ring
  rw [hsum_eq] at htri
  have hsum2 : 2 * Real.log 3 / Δφ + 2 * Real.log 3 / Δφ = 4 * Real.log 3 / Δφ := by ring
  linarith [h1d (x 0), h1d (x 1)]

/-- Global convergence in $C(\mathbb{R}^2, \mathbb{R})$ of the fixed-$L$ chiral product
dynamical free energy density to $\max(0, x_0) + \max(0, x_1)$ as $\Delta_\phi \to \infty$
(`main.tex:1485`). -/
theorem chiralFixedL_dynFreeEnergyRegX_tendsto (L : ℕ) (hL : 1 ≤ L) :
    Tendsto ((dynFreeEnergyRegX (chiralFixedLHeavying L hL).dim).regulatedSeq
      (chiralFixedLHeavying L hL).corr) atTop
      (𝓝 ⟨fun x : R2 ↦ max 0 (x 0) + max 0 (x 1), by fun_prop⟩) := by
  set C : ℝ := 4 * Real.log (L + 1 : ℝ) / L + 4 * Real.log 3
  have hC : Tendsto (fun n : ℕ ↦ C / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [div_eq_mul_inv] using hinv.const_mul C
  refine tendsto_dynFreeEnergyRegX_of_bound' (chiralFixedLHeavying L hL) _ hC fun n x ↦ ?_
  set Δφ : ℝ := ((n + 1 : ℕ) : ℝ)
  have hΔφ : 0 < Δφ := by positivity
  have h1 := abs_chiralProductCrossingCorrelator_dynFreeEnergy_sub_exact_le L hL hΔφ x
  have h2 := abs_chiralExactRateFn_sub_max_le hΔφ x
  have hsum : 4 * Real.log (L + 1 : ℝ) / ((L : ℝ) * Δφ) + 4 * Real.log 3 / Δφ = C / Δφ := by
    dsimp [C]; rw [← div_div, add_div]
  change |(chiralProductCrossingCorrelator L hL (Δφ := Δφ) hΔφ).dynFreeEnergy x -
    (max 0 (x 0) + max 0 (x 1))| ≤ C / Δφ
  linarith [abs_sub_le ((chiralProductCrossingCorrelator L hL (Δφ := Δφ) hΔφ).dynFreeEnergy x)
    (chiralExactRateFn Δφ x) (max 0 (x 0) + max 0 (x 1))]

/-- Pointwise convergence of the fixed-$L$ chiral product dynamical free energy density to
$\max(0, x_0) + \max(0, x_1)$. -/
theorem chiralFixedL_dynFreeEnergy_tendsto (L : ℕ) (hL : 1 ≤ L) (x : R2) :
    Tendsto (fun n ↦ ((chiralFixedLHeavying L hL).corr n).dynFreeEnergy x)
      atTop (𝓝 (max 0 (x 0) + max 0 (x 1))) :=
  ((chiralFixedL_dynFreeEnergyRegX_tendsto L hL).eval_const x).congr fun _ ↦ by
    rw [Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map, ContinuousMap.coe_mk]

/-- Truncated coherent-state approximation $\tilde{\mathcal{H}}_{L, \Delta_\phi}(\boldsymbol{x})$
(`main.tex:1493-1495`). -/
noncomputable def chiralCohStateApprox (L : ℕ) (Δφ : ℝ) (x : R2) : ℝ :=
  ((Nat.centralBinom L : ℝ) ^ 2)⁻¹ *
    ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
      ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2) *
        Real.exp (Δφ * ((k : ℝ) * x 0 + (j : ℝ) * x 1))

theorem chiralCohStateApprox_def (L : ℕ) (Δφ : ℝ) (x : R2) :
    chiralCohStateApprox L Δφ x = ((Nat.centralBinom L : ℝ) ^ 2)⁻¹ *
      ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
        ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2) *
          Real.exp (Δφ * ((k : ℝ) * x 0 + (j : ℝ) * x 1)) := by rfl

/-- Coherent-state truncated rate function
$\frac{2}{\Delta_\phi}\left(\log\frac{1 + e^{\Delta_\phi x_0 / 2}}{2} +
\log\frac{1 + e^{\Delta_\phi x_1 / 2}}{2}\right)$ (`main.tex:1495`). -/
noncomputable def chiralCohRateFn (Δφ : ℝ) (x : R2) : ℝ :=
  (2 / Δφ) *
    (Real.log ((1 + Real.exp (Δφ * x 0 / 2)) / 2) +
      Real.log ((1 + Real.exp (Δφ * x 1 / 2)) / 2))

theorem chiralCohRateFn_def (Δφ : ℝ) (x : R2) :
    chiralCohRateFn Δφ x =
      (2 / Δφ) *
        (Real.log ((1 + Real.exp (Δφ * x 0 / 2)) / 2) +
          Real.log ((1 + Real.exp (Δφ * x 1 / 2)) / 2)) := by rfl

private lemma chiralCohStateApprox_eq_mul_gff (L : ℕ) (Δφ : ℝ) (x : R2) :
    chiralCohStateApprox L Δφ x =
      gffCohStateApprox L Δφ (vec2 (x 0) 0) * gffCohStateApprox L Δφ (vec2 (x 1) 0) := by
  rw [chiralCohStateApprox_def, gffCohStateApprox_def, gffCohStateApprox_def]
  simp only [vec2_zero, vec2_one, add_zero]
  have hterm : (∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
      ((L.choose k : ℝ) ^ 2 * (L.choose j : ℝ) ^ 2) *
        Real.exp (Δφ * ((k : ℝ) * x 0 + (j : ℝ) * x 1))) =
      (∑ k ∈ Finset.range (L + 1), (L.choose k : ℝ) ^ 2 * Real.exp (Δφ * (k : ℝ) * x 0)) *
        (∑ j ∈ Finset.range (L + 1), (L.choose j : ℝ) ^ 2 * Real.exp (Δφ * (j : ℝ) * x 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_add, Real.exp_add]
    have hmul : Δφ * ((k : ℝ) * x 0) = Δφ * (k : ℝ) * x 0 := by ring
    have hmul' : Δφ * ((j : ℝ) * x 1) = Δφ * (j : ℝ) * x 1 := by ring
    rw [hmul, hmul']; ring
  rw [hterm, ← inv_pow, sq]; ring

/-- Exact $L \to \infty$ limit of the coherent-state approximation (`main.tex:1495`). -/
theorem chiralCohStateApprox_rate_tendsto {Δφ : ℝ} (hΔφ : 0 < Δφ) (x : R2) :
    Tendsto (fun L : ℕ ↦ ((L : ℝ) * Δφ)⁻¹ * Real.log (chiralCohStateApprox L Δφ x))
      atTop (𝓝 (chiralCohRateFn Δφ x)) := by
  have h0 := gffCohStateApprox_rate_tendsto hΔφ (vec2 (x 0) 0)
  have h1 := gffCohStateApprox_rate_tendsto hΔφ (vec2 (x 1) 0)
  have hsum := h0.add h1
  have hrhs : gffCohRateFn Δφ (vec2 (x 0) 0) + gffCohRateFn Δφ (vec2 (x 1) 0) =
      chiralCohRateFn Δφ x := by
    rw [gffCohRateFn_def, gffCohRateFn_def, chiralCohRateFn_def]
    simp only [vec2_zero, vec2_one, add_zero]; ring
  rw [hrhs] at hsum
  refine hsum.congr' ((eventually_ge_atTop 1).mono fun L _ ↦ ?_)
  dsimp only
  rw [chiralCohStateApprox_eq_mul_gff,
    Real.log_mul (gffCohStateApprox_pos L Δφ _).ne' (gffCohStateApprox_pos L Δφ _).ne',
    mul_add]

/-- Heavying sequence at fixed $\Delta_\phi > 0$ with $L = n + 1 \to \infty$. -/
@[expose] noncomputable def chiralFixedDeltaPhiHeavying (Δφ : ℝ) (hΔφ : 0 < Δφ) :
    HeavyingSequence where
  dim n := ((n + 1 : ℕ) : ℝ) * Δφ
  dim_mono _ _ h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ h)) hΔφ.le
  dim_tendsto := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hΔφ
  corr n := chiralProductCrossingCorrelator (n + 1) (Nat.succ_pos n) (Δφ := Δφ) hΔφ

@[simp] theorem chiralFixedDeltaPhiHeavying_dim (Δφ : ℝ) (hΔφ : 0 < Δφ) (n : ℕ) :
    (chiralFixedDeltaPhiHeavying Δφ hΔφ).dim n = ((n + 1 : ℕ) : ℝ) * Δφ := by rfl

@[simp] theorem chiralFixedDeltaPhiHeavying_corr (Δφ : ℝ) (hΔφ : 0 < Δφ) (n : ℕ) :
    (chiralFixedDeltaPhiHeavying Δφ hΔφ).corr n =
      chiralProductCrossingCorrelator (n + 1) (Nat.succ_pos n) (Δφ := Δφ) hΔφ := by rfl

private lemma tendsto_four_log_succ_div (Δφ : ℝ) : Tendsto
    (fun n : ℕ ↦ 4 * Real.log (((n + 1 : ℕ) : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) * Δφ)) atTop (𝓝 0) := by
  simpa [Function.comp_apply, div_eq_mul_inv, mul_div_assoc', mul_assoc, mul_comm,
    mul_left_comm] using ((tendsto_log_linear_div_nat' 1 1 one_pos).comp
      (tendsto_add_atTop_nat 1)).const_mul (4 / Δφ)

/-- Exact $L \to \infty$ self-dual free energy density limit
$\sigma_{\mathcal{H}}(\Delta_\phi) = \frac{4}{\Delta_\phi} \log(2 + 2^{-\Delta_\phi/2})$. -/
theorem chiralExactSelfDual_rate_tendsto {Δφ : ℝ} (hΔφ : 0 < Δφ) : Tendsto (fun n : ℕ ↦
    (((n + 1 : ℕ) : ℝ) * Δφ)⁻¹ *
      Real.log ((chiralFixedDeltaPhiHeavying Δφ hΔφ).corr n).unnormSelfDual)
    atTop (𝓝 (chiralExactSigma Δφ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (tendsto_four_log_succ_div Δφ)
  rw [Real.norm_eq_abs, chiralFixedDeltaPhiHeavying_corr,
    chiralProductCrossingCorrelator_unnormSelfDual, chiralProductCorrelator_apply]
  set L : ℕ := n + 1
  have hL : (0 : ℝ) < L := by positivity
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hlo, hhi⟩ := chiralFactor_trinomial_bounds L Δφ hhalf
  have hsd : 1 + (1 / 2 : ℝ) ^ (Δφ / 2) + ((1 / 2 : ℝ) / (1 - 1 / 2)) ^ (Δφ / 2) =
      2 + (2 : ℝ) ^ (-(Δφ / 2)) := by
    rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.one_rpow,
      one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; ring
  rw [hsd] at hlo hhi
  set B₀ : ℝ := 2 + (2 : ℝ) ^ (-(Δφ / 2))
  have hB0_pos : 0 < B₀ := by positivity
  have hC : (1 : ℝ) ≤ (L + 1 : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have hcf_pos : 0 < chiralFactor L Δφ (1 / 2) := chiralFactor_pos L Δφ hhalf
  have hlo' : B₀ ^ ((4 * L : ℕ) : ℝ) / (L + 1 : ℝ) ^ 4 ≤
      chiralFactor L Δφ (1 / 2) * chiralFactor L Δφ (1 / 2) := by
    rw [Real.rpow_natCast]
    calc B₀ ^ (4 * L) / (L + 1 : ℝ) ^ 4
        = (((L + 1 : ℝ) ^ 2)⁻¹ * B₀ ^ (2 * L)) * (((L + 1 : ℝ) ^ 2)⁻¹ * B₀ ^ (2 * L)) := by
          rw [show 4 * L = 2 * L + 2 * L by omega, pow_add,
            show (L + 1 : ℝ) ^ 4 = (L + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ 2 by ring, div_eq_mul_inv,
            mul_inv, mul_mul_mul_comm]; ring_nf
      _ ≤ chiralFactor L Δφ (1 / 2) * chiralFactor L Δφ (1 / 2) :=
          mul_le_mul hlo hlo (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (pow_nonneg hB0_pos.le _))
            hcf_pos.le
  have hhi' : chiralFactor L Δφ (1 / 2) * chiralFactor L Δφ (1 / 2) ≤
      (L + 1 : ℝ) ^ 4 * B₀ ^ ((4 * L : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    calc chiralFactor L Δφ (1 / 2) * chiralFactor L Δφ (1 / 2)
        ≤ B₀ ^ (2 * L) * B₀ ^ (2 * L) := mul_le_mul hhi hhi hcf_pos.le (by positivity)
      _ = B₀ ^ (4 * L) := by rw [show 4 * L = 2 * L + 2 * L by omega, pow_add]
      _ ≤ (L + 1 : ℝ) ^ 4 * B₀ ^ (4 * L) := le_mul_of_one_le_left (by positivity) hC
  have habs := abs_inv_log_sub_le' (a := ((4 * L : ℕ) : ℝ)) (B := B₀)
    (mul_pos hL hΔφ) (mul_pos hcf_pos hcf_pos) hB0_pos hC hlo' hhi'
  rw [show (((4 * L : ℕ) : ℝ) / ((L : ℝ) * Δφ)) = 4 / Δφ by
      push_cast; field_simp [hL.ne', hΔφ.ne'],
    Real.log_pow, Nat.cast_ofNat] at habs
  dsimp [B₀] at habs
  rwa [← chiralExactSigma_def] at habs

/-- Global convergence in $C(\mathbb{R}^2, \mathbb{R})$ of the fixed-$\Delta_\phi$ chiral product
dynamical free energy density to `chiralExactRateFn Δφ` as $L \to \infty$ (`main.tex:1493-1496`). -/
theorem chiralExact_dynFreeEnergyRegX_tendsto {Δφ : ℝ} (hΔφ : 0 < Δφ) :
    Tendsto ((dynFreeEnergyRegX (chiralFixedDeltaPhiHeavying Δφ hΔφ).dim).regulatedSeq
      (chiralFixedDeltaPhiHeavying Δφ hΔφ).corr) atTop
      (𝓝 ⟨chiralExactRateFn Δφ, continuous_chiralExactRateFn Δφ⟩) :=
  tendsto_dynFreeEnergyRegX_of_bound' (chiralFixedDeltaPhiHeavying Δφ hΔφ) _
    (tendsto_four_log_succ_div Δφ) fun n x ↦
      abs_chiralProductCrossingCorrelator_dynFreeEnergy_sub_exact_le (n + 1) (Nat.succ_pos n) hΔφ x

/-- Pointwise convergence of the fixed-$\Delta_\phi$ chiral product dynamical free energy density to
`chiralExactRateFn Δφ x`. -/
theorem chiralExact_dynFreeEnergy_tendsto {Δφ : ℝ} (hΔφ : 0 < Δφ) (x : R2) :
    Tendsto (fun n ↦ ((chiralFixedDeltaPhiHeavying Δφ hΔφ).corr n).dynFreeEnergy x)
      atTop (𝓝 (chiralExactRateFn Δφ x)) :=
  ((chiralExact_dynFreeEnergyRegX_tendsto hΔφ).eval_const x).congr fun _ ↦ by
    rw [Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map, ContinuousMap.coe_mk]

/-- Counterexample witnessing the Section 4.2 truncation discrepancy (`main.tex:1493-1496`). -/
theorem chiralExactRateFn_paper_truncation_counterexample :
    chiralExactRateFn 1 (vec2 1 1) < chiralCohRateFn 1 (vec2 1 1) ∧
      ∀ {Δφ : ℝ}, 0 < Δφ → 2 * Real.log 4 / Δφ < chiralExactSigma Δφ := by
  refine ⟨?_, fun {Δφ} hΔφ ↦ ?_⟩
  · rw [chiralExactRateFn_def, chiralCohRateFn_def, vec2_zero, vec2_one]
    refine mul_lt_mul_of_pos_left (add_lt_add ?_ ?_) (by norm_num) <;>
    · refine Real.log_lt_log (chiralExactQ_pos 1 1) ?_
      set e : ℝ := Real.exp 1
      have he_gt : (2.7 : ℝ) < e := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he_lt : e < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h1e : 0 < 1 + e := by positivity
      have hrt2_lt : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hre_gt : (1.6 : ℝ) < √e := by rw [Real.lt_sqrt (by norm_num)]; linarith
      have hrtz_lt : √(e / (1 + e)) < (0.86 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ h1e]; nlinarith
      have hz_eq : zOfX 1 ^ ((1 : ℝ) / 2) = √(e / (1 + e)) := by
        rw [← Real.sqrt_eq_rpow, zOfX_apply]
      have he_eq : Real.exp ((1 : ℝ) * 1 / 2) = √e := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
      have h2_eq : (2 : ℝ) ^ (-((1 : ℝ) / 2)) = (√2)⁻¹ := by
        rw [Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow]
      rw [hz_eq, he_eq, h2_eq, div_lt_div_iff₀ (by positivity) two_pos]
      have hlhs : (1 + √(e / (1 + e)) + √e) * 2 < 2 * (1 + √e) + 2 * 0.86 := by linarith
      have hrhs : 2 * (1 + √e) + (1 + 1.6) / 1.42 ≤ (1 + √e) * (2 + (√2)⁻¹) := by
        have h1 : (1 + 1.6) / 1.42 ≤ (1 + √e) / √2 :=
          div_le_div₀ (by positivity) (by linarith) (Real.sqrt_pos.mpr two_pos) hrt2_lt.le
        calc 2 * (1 + √e) + (1 + 1.6) / 1.42
            ≤ 2 * (1 + √e) + (1 + √e) / √2 := by linarith
          _ = (1 + √e) * (2 + (√2)⁻¹) := by ring
      linarith
  · rw [chiralExactSigma_def]
    have h4 : 2 * Real.log 4 / Δφ = (4 / Δφ) * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; ring
    rw [h4]
    have hgt : 2 < 2 + (2 : ℝ) ^ (-(Δφ / 2)) := by
      linarith [Real.rpow_pos_of_pos two_pos (-(Δφ / 2))]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log two_pos hgt) (div_pos (by norm_num) hΔφ)

private lemma chiral_base_ratio_le_exp_quad {Δφ : ℝ} (hΔφ : 0 < Δφ) (ξ : ℝ) :
    (1 + zOfX ξ ^ (Δφ / 2) + Real.exp (Δφ * ξ / 2)) / (2 + (2 : ℝ) ^ (-(Δφ / 2))) ≤
      Real.exp (Δφ * ξ / 4 + (Δφ * ξ / 4) ^ 2 / 2) := by
  set a : ℝ := Δφ * ξ / 4
  have hz_half : zOfX ξ ≤ (1 / 2) * Real.exp (ξ / 2) := by
    have hsq : 0 ≤ (Real.exp (ξ / 2) - 1) ^ 2 := sq_nonneg _
    have h2 : Real.exp ξ = Real.exp (ξ / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have hex : 0 ≤ Real.exp (ξ / 2) := (Real.exp_pos _).le
    rw [zOfX_apply, div_le_iff₀ (by positivity), h2]; nlinarith
  have hz : zOfX ξ ^ (Δφ / 2) ≤ (2 : ℝ) ^ (-(Δφ / 2)) * Real.exp a := by
    have h1 := Real.rpow_le_rpow (zOfX_pos ξ).le hz_half (by positivity : 0 ≤ Δφ / 2)
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, one_div,
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, ← Real.exp_mul] at h1
    exact h1.trans_eq (by congr 2; dsimp [a]; ring)
  have he1 : Real.exp a * Real.exp a = Real.exp (Δφ * ξ / 2) := by
    rw [← Real.exp_add]; dsimp [a]; ring_nf
  have he2 : Real.exp a * Real.exp (-a) = 1 := by simp [← Real.exp_add]
  have hsum : 1 + Real.exp (Δφ * ξ / 2) = 2 * Real.exp a * Real.cosh a := by
    rw [Real.cosh_eq]; linarith
  have h3 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.exp_pos a).le
    (Real.one_le_cosh a)) (Real.rpow_nonneg zero_le_two (-(Δφ / 2)))
  exact ((div_le_iff₀ (by positivity)).mpr (by linarith)).trans
    ((mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq a) (Real.exp_pos a).le).trans_eq
      (Real.exp_add _ _).symm)

private lemma chiral_one_sided_tail_le (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ((chiralProductCrossingCorrelator L hL (Δφ := Δφ) hΔφ).rescaledMeasure : Measure R2).real
        {η : R2 | d / 2 ≤ s * (η 0 - 1 / √2)} ≤
      (L + 1 : ℝ) ^ 4 * Real.exp (-((L : ℝ) * (Δφ / (Δφ + 1)) * d ^ 2 / 32)) := by
  let G := chiralProductCrossingCorrelator L hL (Δφ := Δφ) hΔφ
  let Δ : ℝ := (L : ℝ) * Δφ
  set v : ℝ := d / (8 * (Δφ + 1)); set u : ℝ := s * v; set c : R2 := vec2 (Δ * u) 0
  have hΔ : 0 < Δ := mul_pos (Nat.cast_pos.mpr hL) hΔφ
  have hv_pos : 0 < v := div_pos hd0 (by linarith)
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hu_abs : |u| = v := by rw [show u = s * v from rfl, abs_mul, hs1, one_mul, abs_of_pos hv_pos]
  have hsMax1 : (1 : ℝ) < sMax := by
    rw [sMax_eq_sStar, sStar_def, rhoStar_inv, ← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, Real.sqrt_nonneg 2])
  have hv_le : v ≤ 1 / 8 := by
    dsimp [v]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hu_half : |u| ≤ sMax / 2 := hu_abs.le.trans (hv_le.trans (by linarith))
  have hu_mem : u ∈ Ioo (-sMax) sMax :=
    ⟨by linarith [(abs_le.mp hu_half).1, sMax_pos], by linarith [(abs_le.mp hu_half).2, sMax_pos]⟩
  have hc0 : c 0 / Δ = u := by simp [c, mul_div_cancel_left₀ _ hΔ.ne']
  have hc1 : c 1 / Δ = 0 := by simp [c]
  have hint := G.integrable_exp_inner_rescaledMeasure (c := c) (by simp [c]; nlinarith [hu_mem.2])
    (by simpa [c] using mul_pos hΔ sMax_pos)
  set S : Set R2 := {η : R2 | d / 2 ≤ s * (η 0 - 1 / √2)}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const).const_mul s).measurable
  have hmarkov : Real.exp (Δ * (u / √2 + v * d / 2)) * (G.rescaledMeasure : Measure R2).real S ≤
      G.mgfRescaled c := by
    have h1 := setIntegral_mono_on (integrableOn_const
      (C := Real.exp (Δ * (u / √2 + v * d / 2))) (hs := measure_ne_top _ S)) hint.integrableOn hS
      fun η hη ↦ Real.exp_le_exp.mpr <| by
        rw [r2_inner_eq, vec2_zero, vec2_one, zero_mul, add_zero]
        have hη' : v * (d / 2) ≤ v * (s * (η 0 - 1 / √2)) :=
          mul_le_mul_of_nonneg_left hη hv_pos.le
        have hrew : v * (s * (η 0 - 1 / √2)) = u * η 0 - u / √2 := by dsimp [u]; ring
        have hle : u / √2 + v * d / 2 ≤ u * η 0 := by linarith
        exact (mul_le_mul_of_nonneg_left hle hΔ.le).trans_eq (mul_assoc Δ u (η 0)).symm
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1; rw [G.mgfRescaled_def]
    exact h1.trans (setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))
  have hmgf : G.mgfRescaled c ≤ (L + 1 : ℝ) ^ 4 *
      Real.exp (Δ * (sInv u / 2 + Δφ * (sInv u) ^ 2 / 16)) := by
    rw [G.mgfRescaled_eq_evalX_sInv (hc0 ▸ hu_mem) (hc1 ▸ ⟨neg_lt_zero.mpr sMax_pos, sMax_pos⟩),
      hc0, hc1, sInv_zero]
    have hev : G.evalX (vec2 (sInv u) 0) =
        (chiralFactor L Δφ (zOfX (sInv u)) / chiralFactor L Δφ (1 / 2)) *
          (chiralFactor L Δφ (zOfX 0) / chiralFactor L Δφ (1 / 2)) := by
      dsimp [G]
      rw [chiralProductCrossingCorrelator_evalX, vec2_zero, vec2_one,
        chiralProductCorrelator_apply, chiralProductCorrelator_apply]; ring
    rw [hev, zOfX_zero, div_self (chiralFactor_pos L Δφ ⟨by norm_num, by norm_num⟩).ne', mul_one]
    have hb := (chiralFactor_zOfX_div_selfDual_bounds L Δφ (sInv u)).2
    have hpow : ((1 + zOfX (sInv u) ^ (Δφ / 2) + Real.exp (Δφ * sInv u / 2)) /
        (2 + (2 : ℝ) ^ (-(Δφ / 2)))) ^ (2 * L) ≤
        Real.exp (Δ * (sInv u / 2 + Δφ * (sInv u) ^ 2 / 16)) :=
      (pow_le_pow_left₀ (chiralExactQ_pos Δφ (sInv u)).le
        (chiral_base_ratio_le_exp_quad hΔφ (sInv u)) (2 * L)).trans_eq (by
          rw [← Real.exp_nat_mul]; congr 1; dsimp [Δ]; push_cast; ring)
    have hL4 : (L + 1 : ℝ) ^ 2 ≤ (L + 1 : ℝ) ^ 4 := by
      calc (L + 1 : ℝ) ^ 2 = (L + 1 : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (L + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (sq_nonneg _)
        _ = (L + 1 : ℝ) ^ 4 := by ring
    exact hb.trans (mul_le_mul hL4 hpow (pow_nonneg (chiralExactQ_pos Δφ (sInv u)).le _)
      (by positivity))
  have hexp_bound : sInv u / 2 + Δφ * (sInv u) ^ 2 / 16 - (u / √2 + v * d / 2) ≤
      -(d ^ 2 / (32 * (Δφ + 1))) := by
    have huv2 : u ^ 2 = v ^ 2 := by dsimp [u]; rw [mul_pow]; rcases hs with rfl | rfl <;> ring
    have hxi := huv2 ▸ abs_sInv_sub_sqrt_two_mul_le hu_half
    have htri := abs_add_le (sInv u - √2 * u) (√2 * u)
    simp only [sub_add_cancel, abs_mul, abs_of_pos (Real.sqrt_pos.mpr two_pos), hu_abs] at htri
    have hrt : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hv4 : 4 * v ^ 2 ≤ v / 2 := by nlinarith
    have habs_s : |sInv u| ≤ 2 * v := by nlinarith
    have hsq : (sInv u) ^ 2 ≤ 4 * v ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (sInv u)]
    have h2u : √2 * u / 2 = u / √2 := by
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']; rw [Real.sq_sqrt zero_le_two]; ring
    have h1 : (2 + Δφ / 4) * v ≤ d / 4 := by
      dsimp [v]; rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have hv2 : (2 + Δφ / 4) * v ^ 2 ≤ v * d / 4 := by nlinarith
    have h3 : v * d / 4 = d ^ 2 / (32 * (Δφ + 1)) := by
      dsimp [v]; field_simp [(by linarith : Δφ + 1 ≠ 0)]; norm_num
    nlinarith [(abs_le.mp hxi).2]
  refine ((le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hmgf)).trans ?_
  rw [mul_div_assoc, ← Real.exp_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hexp_bound
    hΔ.le).trans_eq (by dsimp [Δ]; field_simp [(by linarith : Δφ + 1 ≠ 0)]))) (by positivity)

/-- Non-asymptotic Chernoff concentration tail bound for the rescaled chiral product OPE measure
around $(1/\sqrt{2}, 1/\sqrt{2})$. -/
theorem chiralCrossingCorrelator_rescaledMeasure_tail_le
    (L : ℕ) (hL : 1 ≤ L) {Δφ : ℝ} (hΔφ : 0 < Δφ) {δ : ℝ} (hδ : 0 < δ) :
    ((chiralProductCrossingCorrelator L hL (Δφ := Δφ) hΔφ).rescaledMeasure : Measure R2).real
        {η : R2 | δ ≤ dist η (vec2 (1 / √2) (1 / √2))} ≤
      4 * (L + 1 : ℝ) ^ 4 * Real.exp (-((L : ℝ) * (Δφ / (Δφ + 1)) * (min 1 δ) ^ 2 / 32)) := by
  set G := chiralProductCrossingCorrelator L hL (Δφ := Δφ) hΔφ
  set μ : Measure R2 := (G.rescaledMeasure : Measure R2)
  set d : ℝ := min 1 δ; have hd0 : 0 < d := lt_min one_pos hδ; have hd1 : d ≤ 1 := min_le_left 1 δ
  set A0 : Set R2 := {η : R2 | d / 2 ≤ |η 0 - 1 / √2|}
  set A1 : Set R2 := {η : R2 | d / 2 ≤ |η 1 - 1 / √2|}
  have hsub : {η : R2 | δ ≤ dist η (vec2 (1 / √2) (1 / √2))} ⊆ A0 ∪ A1 := fun η hη ↦ by
    have hdist : dist η (vec2 (1 / √2) (1 / √2)) ≤ |η 0 - 1 / √2| + |η 1 - 1 / √2| := by
      rw [dist_eq_norm, r2_norm_eq, Real.sqrt_le_left (by positivity)]
      simp only [PiLp.sub_apply, vec2_zero, vec2_one]
      nlinarith [sq_abs (η 0 - 1 / √2), sq_abs (η 1 - 1 / √2), abs_nonneg (η 0 - 1 / √2),
        abs_nonneg (η 1 - 1 / √2)]
    by_contra hnot; simp only [mem_union, not_or, mem_ofPred_eq, not_le, A0, A1] at hnot
    linarith [hη.out, min_le_right 1 δ]
  have hμA1 : μ.real A1 = μ.real A0 := by
    have hmA0 : MeasurableSet A0 := measurableSet_le measurable_const
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const).abs.measurable
    have hpre : A1 = chiralSwap ⁻¹' A0 := by ext η; simp [A0, A1]
    rw [hpre, Measure.real_def, Measure.real_def]; congr 1
    rw [← Measure.map_apply measurable_chiralSwap hmA0, G.rescaledMeasure_chiral]
  have hA0_sub : A0 ⊆ {η : R2 | d / 2 ≤ (1 : ℝ) * (η 0 - 1 / √2)} ∪
      {η : R2 | d / 2 ≤ (-1 : ℝ) * (η 0 - 1 / √2)} := fun η hη ↦ by
    rw [mem_ofPred_eq] at hη; rcases le_or_gt 0 (η 0 - 1 / √2) with h | h <;> [left; right] <;>
      rw [mem_ofPred_eq] <;> [rw [abs_of_nonneg h] at hη; rw [abs_of_neg h] at hη] <;> linarith
  linarith [(measureReal_mono (μ := μ) hsub).trans (measureReal_union_le (μ := μ) A0 A1),
    (measureReal_mono (μ := μ) hA0_sub).trans (measureReal_union_le (μ := μ) _ _),
    chiral_one_sided_tail_le L hL hΔφ hd0 hd1 (Or.inl rfl),
    chiral_one_sided_tail_le L hL hΔφ hd0 hd1 (Or.inr rfl)]

/-- Weak convergence of the fixed-$\Delta_\phi$ rescaled chiral product OPE measures to the Type 0
Dirac measure `nuZero` as $L \to \infty$ (`main.tex:1489-1492`). -/
theorem chiralFixedDeltaPhi_rescaledMeasure_tendsto {Δφ : ℝ} (hΔφ : 0 < Δφ) :
    Tendsto (fun n ↦ ((chiralFixedDeltaPhiHeavying Δφ hΔφ).corr n).rescaledMeasure)
      atTop (𝓝 nuZero) := by
  refine tendsto_nuZero_of_tail_tendsto fun {δ} hδ ↦ ?_
  set c : ℝ := (Δφ / (Δφ + 1)) * (min 1 δ) ^ 2 / 32; have hc : 0 < c := by positivity
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hc)).const_mul
    (64 / c ^ 4)
  rw [mul_zero] at h1; refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h1
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpow4 : 4 * (((n + 1 : ℕ) : ℝ) + 1) ^ 4 ≤ 64 * ((n + 1 : ℕ) : ℝ) ^ 4 := by
    have h2 : (((n + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by linarith
    have := pow_le_pow_left₀ (by positivity) h2 4
    linarith [show (2 * ((n + 1 : ℕ) : ℝ)) ^ 4 = 16 * ((n + 1 : ℕ) : ℝ) ^ 4 by ring]
  exact (chiralCrossingCorrelator_rescaledMeasure_tail_le (n + 1) (Nat.succ_pos n) hΔφ hδ).trans <|
    (mul_le_mul_of_nonneg_right hpow4 (Real.exp_pos _).le).trans_eq
      (by simp only [Function.comp_apply, c]; field_simp [hc.ne'])

end Papers.arxiv_2603_28853

