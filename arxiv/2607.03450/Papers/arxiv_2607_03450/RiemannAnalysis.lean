module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorina Barza, Martin Lind, "A variation on
   the Pólya-Segő principle in one dimension", arXiv:2607.03450,
   https://arxiv.org/abs/2607.03450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03450.RiemannGauss
public import Papers.arxiv_2607_03450.RiemannUpper

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Variational and Hölder Regularity of Riemann's Function

Exports the full variational regularity theory of Riemann's function `riemannFunc` on `[0, 2]`
completely under standard Lean axioms, combining `RiemannUpper` and `RiemannGauss` with the
local oscillation lower bound and coprime rational interval packing to establish infinite
$p$-variation for $0 < p < 4 / 3$:
- `riemannFunc_holderWith`, `riemannFunc_continuous`, `riemannFunc_periodic` (via `RiemannUpper`)
- `hasFinitePVariationOn_riemannFunc_of_gt` (via `RiemannUpper`): finite $p$-variation for
  $p > 4 / 3$
- `not_hasFinitePVariationOn_riemannFunc_of_lt`: infinite $p$-variation for $0 < p < 4 / 3$

## Main declarations

- `riemannFunc`, `riemannFunc_def`, `riemannFunc_holderWith`, `riemannFunc_continuous`,
  `riemannFunc_periodic`: re-exported from `RiemannUpper`.
- `hasFinitePVariationOn_riemannFunc_of_gt`: re-exported from `RiemannUpper`.
- `not_hasFinitePVariationOn_riemannFunc_of_lt`: infinite $p$-variation on `[0, 2]` for
  $0 < p < 4 / 3$.

## Source correspondence

Corresponds to `PolyaSzegoNew.tex`, Section 4.1 (`\label{riemann}`
and `\label{p-var-R}`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal FourierTransform NNReal Real Topology

namespace Papers.arxiv_2607_03450

/-! ### Lower bound: infinite `p`-variation on `[0, 2]` for `0 < p < 4 / 3` -/

private lemma riemannFunc_local_osc_lb :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < c ∧
      ∀ (q m : ℕ), Odd q → Nat.Coprime m q →
        ∃ y ∈ Icc (2 * (m : ℝ) / q - δ / (q : ℝ) ^ 2) (2 * (m : ℝ) / q + δ / (q : ℝ) ^ 2),
          c * (q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ |riemannFunc y - riemannFunc (2 * (m : ℝ) / q)| := by
  obtain ⟨K₀₂, K₁₂, hK₀₂, hK₁₂, hbd0₂, hbd₂⟩ := testG_fourier_decay (j := 2) (Or.inl rfl)
  obtain ⟨K₀₃, K₁₃, hK₀₃, hK₁₃, hbd0₃, hbd₃⟩ := testG_fourier_decay (j := 3) (Or.inr rfl)
  obtain ⟨him2, hre2⟩ := fourier_testG_zero_pos (j := 2) (Or.inl rfl)
  obtain ⟨him3, hre3⟩ := fourier_testG_zero_pos (j := 3) (Or.inr rfl)
  let c₂ : ℝ := (𝓕 (testG 2) 0).re
  let c₃ : ℝ := (𝓕 (testG 3) 0).re
  let δ : ℝ := min (1 / 8) (min (c₂ / (16 * K₁₂)) (c₃ / (16 * K₁₃)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ8 : δ ≤ 1 / 8 := min_le_left _ _
  have hK2_le : 4 * K₁₂ * δ ≤ c₂ / 4 := by
    have h1 : δ ≤ c₂ / (16 * K₁₂) := (min_le_right _ _).trans (min_le_left _ _)
    calc 4 * K₁₂ * δ ≤ 4 * K₁₂ * (c₂ / (16 * K₁₂)) := by gcongr
      _ = c₂ / 4 := by field_simp [hK₁₂.ne']; ring
  have hK3_le : 4 * K₁₃ * δ ≤ c₃ / 4 := by
    have h1 : δ ≤ c₃ / (16 * K₁₃) := (min_le_right _ _).trans (min_le_right _ _)
    calc 4 * K₁₃ * δ ≤ 4 * K₁₃ * (c₃ / (16 * K₁₃)) := by gcongr
      _ = c₃ / 4 := by field_simp [hK₁₃.ne']; ring
  let M₂ : ℝ := 1 + ∫ t in (-1 : ℝ)..1, |iteratedDeriv 2 bumpPhi t|
  let M₃ : ℝ := 1 + ∫ t in (-1 : ℝ)..1, |iteratedDeriv 3 bumpPhi t|
  have hM2 : 0 < M₂ := by
    have : 0 ≤ ∫ t in (-1 : ℝ)..1, |iteratedDeriv 2 bumpPhi t| :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _
    linarith
  have hM3 : 0 < M₃ := by
    have : 0 ≤ ∫ t in (-1 : ℝ)..1, |iteratedDeriv 3 bumpPhi t| :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _
    linarith
  let c : ℝ := min (Real.pi ^ 2 * δ ^ (1 / 2 : ℝ) * c₂ / (8 * M₂))
    (Real.pi ^ 3 * δ ^ (1 / 2 : ℝ) * c₃ / (8 * M₃))
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨δ, c, hδ0, hδ8, hc0, fun q m hq hm ↦ ?_⟩
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  let x₀ : ℝ := 2 * (m : ℝ) / q
  let h : ℝ := δ / (q : ℝ) ^ 2
  have hh0 : 0 < h := by positivity
  let G₀ : ℂ := ∑ a ∈ Finset.range q, Complex.exp (2 * Real.pi * Complex.I *
    (((m : ℝ) * (a : ℝ) ^ 2) / (q : ℝ)))
  have hG₀_norm : ‖G₀‖ = Real.sqrt q := by
    simpa [G₀] using norm_gaussSum_eq_sqrt hq m hm 0
  have hG₀_sq : G₀.re ^ 2 + G₀.im ^ 2 = q := by
    have hns : Complex.normSq G₀ = ‖G₀‖ ^ 2 := Complex.normSq_eq_norm_sq G₀
    rw [hG₀_norm, Real.sq_sqrt hq0.le] at hns
    simpa [Complex.normSq_apply, sq] using hns
  have hqr : (1 / 2 : ℝ) * Real.sqrt q ≤ |G₀.im| ∨ (1 / 2 : ℝ) * Real.sqrt q ≤ |G₀.re| := by
    by_contra hnot; push Not at hnot
    have him : G₀.im ^ 2 < q / 4 := by
      rw [← sq_abs]
      calc |G₀.im| ^ 2 < ((1 / 2 : ℝ) * Real.sqrt q) ^ 2 :=
            pow_lt_pow_left₀ hnot.1 (abs_nonneg _) (by norm_num)
        _ = q / 4 := by rw [mul_pow, Real.sq_sqrt hq0.le]; ring
    have hre : G₀.re ^ 2 < q / 4 := by
      rw [← sq_abs]
      calc |G₀.re| ^ 2 < ((1 / 2 : ℝ) * Real.sqrt q) ^ 2 :=
            pow_lt_pow_left₀ hnot.2 (abs_nonneg _) (by norm_num)
        _ = q / 4 := by rw [mul_pow, Real.sq_sqrt hq0.le]; ring
    linarith
  have hosc_pair : ∀ (j : ℕ) (Mj : ℝ), Mj = 1 + ∫ t in (-1 : ℝ)..1, |iteratedDeriv j bumpPhi t| →
      0 < Mj → 1 ≤ j →
      ∃ y ∈ Icc (x₀ - h) (x₀ + h),
        |∫ t in (-1 : ℝ)..1, riemannFunc (x₀ + h * t) * iteratedDeriv j bumpPhi t| / Mj ≤
          |riemannFunc y - riemannFunc x₀| := by
    intro j Mj hMj_eq hMj0 hj1
    let φj : ℝ → ℝ := iteratedDeriv j bumpPhi
    have hφj_cont : Continuous φj := bumpPhi_contDiff.continuous_iteratedDeriv j (by simp)
    have hφ_int_zero : ∫ t in (-1 : ℝ)..1, φj t = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      let ψ : ℝ → ℝ := iteratedDeriv k bumpPhi
      have hψ_deriv : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt ψ (φj t) t := fun t _ ↦ by
        have hcd_succ : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) bumpPhi := bumpPhi_contDiff.of_le (by simp)
        have hcd : DifferentiableAt ℝ ψ t :=
          (hcd_succ.of_le (by simp only [Nat.cast_add, Nat.cast_one,
            le_refl])).differentiable_iteratedDeriv' k t
        have hsucc : φj t = deriv ψ t := by
          dsimp only [φj, ψ]; rw [iteratedDeriv_succ]
        rw [hsucc]
        exact hcd.hasDerivAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv
        (hφj_cont.intervalIntegrable (-1) 1)]
      have h1 : ψ 1 = 0 := by
        have hcd : Continuous ψ := bumpPhi_contDiff.continuous_iteratedDeriv k (by simp)
        have ht : Tendsto (fun ε : ℝ ↦ ψ (1 + ε)) (𝓝[>] 0) (𝓝 (ψ 1)) := by
          have hadd : Tendsto (fun ε : ℝ ↦ (1 : ℝ) + ε) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
            simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ (1 : ℝ) + ε).tendsto 0)
          exact ((hcd.tendsto 1).comp hadd).mono_left nhdsWithin_le_nhds
        have h0 : Tendsto (fun ε : ℝ ↦ ψ (1 + ε)) (𝓝[>] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with ε hε
            have hε0 : 0 < ε := Set.mem_Ioi.mp hε
            exact (bumpPhi_iteratedDeriv_eq_zero_of_notMem k
              (fun hmem ↦ by linarith [hmem.2])).symm)
        exact tendsto_nhds_unique ht h0
      have hm1 : ψ (-1) = 0 := by
        have hcd : Continuous ψ := bumpPhi_contDiff.continuous_iteratedDeriv k (by simp)
        have ht : Tendsto (fun ε : ℝ ↦ ψ (-1 - ε)) (𝓝[>] 0) (𝓝 (ψ (-1))) := by
          have hsub : Tendsto (fun ε : ℝ ↦ (-1 : ℝ) - ε) (𝓝 (0 : ℝ)) (𝓝 (-1 : ℝ)) := by
            simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ (-1 : ℝ) - ε).tendsto 0)
          exact ((hcd.tendsto (-1)).comp hsub).mono_left nhdsWithin_le_nhds
        have h0 : Tendsto (fun ε : ℝ ↦ ψ (-1 - ε)) (𝓝[>] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with ε hε
            have hε0 : 0 < ε := Set.mem_Ioi.mp hε
            exact (bumpPhi_iteratedDeriv_eq_zero_of_notMem k
              (fun hmem ↦ by linarith [hmem.1])).symm)
        exact tendsto_nhds_unique ht h0
      rw [h1, hm1, sub_zero]
    have hdiff_int : ∫ t in (-1 : ℝ)..1, riemannFunc (x₀ + h * t) * φj t =
        ∫ t in (-1 : ℝ)..1, (riemannFunc (x₀ + h * t) - riemannFunc x₀) * φj t := by
      have hc1 : Continuous fun t : ℝ ↦ riemannFunc (x₀ + h * t) * φj t :=
        (riemannFunc_continuous.comp (by fun_prop)).mul hφj_cont
      have hc2 : Continuous fun t : ℝ ↦ riemannFunc x₀ * φj t := continuous_const.mul hφj_cont
      rw [show (fun t : ℝ ↦ (riemannFunc (x₀ + h * t) - riemannFunc x₀) * φj t) =
          fun t ↦ riemannFunc (x₀ + h * t) * φj t - riemannFunc x₀ * φj t by ext t; ring,
        intervalIntegral.integral_sub (hc1.intervalIntegrable (-1) 1)
          (hc2.intervalIntegrable (-1) 1),
        intervalIntegral.integral_const_mul, hφ_int_zero, mul_zero, sub_zero]
    have hcont_d : Continuous fun t : ℝ ↦ |riemannFunc (x₀ + h * t) - riemannFunc x₀| :=
      ((riemannFunc_continuous.comp (by fun_prop)).sub continuous_const).abs
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
      (⟨0, by norm_num, by norm_num⟩ : (Icc (-1 : ℝ) 1).Nonempty) hcont_d.continuousOn
    let D := |riemannFunc (x₀ + h * t₀) - riemannFunc x₀|
    have hle_int : |∫ t in (-1 : ℝ)..1, riemannFunc (x₀ + h * t) * φj t| ≤ D * Mj := by
      rw [hdiff_int]
      have h1 := intervalIntegral.abs_integral_le_integral_abs
        (f := fun t : ℝ ↦ (riemannFunc (x₀ + h * t) - riemannFunc x₀) * φj t)
        (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      have h2 : ∫ t in (-1 : ℝ)..1, |(riemannFunc (x₀ + h * t) - riemannFunc x₀) * φj t| ≤
          ∫ t in (-1 : ℝ)..1, D * |φj t| := by
        have hi1 : IntervalIntegrable
            (fun t : ℝ ↦ |(riemannFunc (x₀ + h * t) - riemannFunc x₀) * φj t|) volume (-1) 1 :=
          (((riemannFunc_continuous.comp (by fun_prop)).sub continuous_const).mul
            hφj_cont).abs.intervalIntegrable (-1) 1
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ D * |φj t|) volume (-1) 1 :=
          (hφj_cont.abs.const_mul D).intervalIntegrable (-1) 1
        refine intervalIntegral.integral_mono_on (by norm_num) hi1 hi2 fun t ht ↦ ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ht₀_max ht) (abs_nonneg _)
      rw [intervalIntegral.integral_const_mul] at h2
      have hD0 : 0 ≤ D := abs_nonneg _
      have hMj_gt : ∫ t in (-1 : ℝ)..1, |φj t| ≤ Mj := by rw [hMj_eq]; linarith
      calc |∫ t in (-1 : ℝ)..1, (riemannFunc (x₀ + h * t) - riemannFunc x₀) * φj t|
          ≤ D * ∫ t in (-1 : ℝ)..1, |φj t| := h1.trans h2
        _ ≤ D * Mj := mul_le_mul_of_nonneg_left hMj_gt hD0
    refine ⟨x₀ + h * t₀, ⟨by nlinarith [ht₀_mem.1], by nlinarith [ht₀_mem.2]⟩,
      (div_le_iff₀ hMj0).mpr hle_int⟩
  rcases hqr with him_ge | hre_ge
  · have hgp := tsum_gauss_poisson (j := 2) (Or.inl rfl) hq m hm hδ0 hK₀₂ hK₁₂ hbd0₂ hbd₂
    let Z₂ : ℂ := ∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I *
      (((m : ℝ) * (k : ℝ) ^ 2) / (q : ℝ))) * testF 2 δ ((k : ℝ) / q)
    have him_diff : |(Z₂ - 𝓕 (testF 2 δ) 0 * G₀).im| ≤
        Real.sqrt q * δ ^ (-(3 / 2 : ℝ)) * (c₂ / 4) := by
      have h1 := (Complex.abs_im_le_norm _).trans hgp
      rw [show -((2 * (2 : ℕ) - 1 : ℝ)) / 2 = -(3 / 2 : ℝ) by norm_num] at h1
      exact h1.trans (by gcongr)
    have hF0_eq : 𝓕 (testF 2 δ) 0 = ((δ ^ (-(3 / 2 : ℝ)) * c₂ : ℝ) : ℂ) := by
      rw [fourier_testF_eq (by norm_num) hδ0 0, zero_div,
        show -((2 * (2 : ℕ) - 1 : ℝ)) / 2 = -(3 / 2 : ℝ) by norm_num]
      apply Complex.ext
      · simp [c₂]
      · simp [him2]
    have hZ2_im : δ ^ (-(3 / 2 : ℝ)) * c₂ * Real.sqrt q / 4 ≤ |Z₂.im| := by
      have hfg : (𝓕 (testF 2 δ) 0 * G₀).im = δ ^ (-(3 / 2 : ℝ)) * c₂ * G₀.im := by
        rw [hF0_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have htri : |(𝓕 (testF 2 δ) 0 * G₀).im| - |(Z₂ - 𝓕 (testF 2 δ) 0 * G₀).im| ≤ |Z₂.im| := by
        have h := abs_sub_abs_le_abs_sub (𝓕 (testF 2 δ) 0 * G₀).im Z₂.im
        rw [Complex.sub_im, abs_sub_comm] at him_diff ⊢; linarith
      have hlb : δ ^ (-(3 / 2 : ℝ)) * c₂ * ((1 / 2 : ℝ) * Real.sqrt q) ≤
          |(𝓕 (testF 2 δ) 0 * G₀).im| := by
        rw [hfg, abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left him_ge (by positivity)
      linarith
    have hI2_eq := riemann_pair_bump_eq (j := 2) (Or.inl rfl) hq.pos m hδ0
    simp only [↓reduceIte] at hI2_eq
    have hI2_lb : (Real.pi ^ 2 * δ ^ (1 / 2 : ℝ) * c₂ / 8) * (q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        |∫ t in (-1 : ℝ)..1, riemannFunc (x₀ + h * t) * iteratedDeriv 2 bumpPhi t| := by
      rw [hI2_eq, abs_mul, abs_neg, abs_of_pos (by positivity)]
      have hq_pow : Real.sqrt q / (q : ℝ) ^ 2 = (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_sub hq0]; norm_num
      have hδ_pow : δ ^ (2 : ℝ) * δ ^ (-(3 / 2 : ℝ)) = δ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hδ0]; norm_num
      have h_alg : (Real.pi ^ 2 * δ ^ (1 / 2 : ℝ) * c₂ / 8) * (q : ℝ) ^ (-(3 / 2 : ℝ)) =
          (Real.pi ^ 2 * δ ^ 2 / (2 * (q : ℝ) ^ 2)) *
            (δ ^ (-(3 / 2 : ℝ)) * c₂ * Real.sqrt q / 4) := by
        rw [← hq_pow, ← hδ_pow, Real.rpow_two]; ring
      rw [h_alg]
      exact mul_le_mul_of_nonneg_left hZ2_im (by positivity)
    obtain ⟨y, hy_mem, hy_bd⟩ := hosc_pair 2 M₂ rfl hM2 (by norm_num)
    refine ⟨y, hy_mem, ?_⟩
    have hc_le : c ≤ Real.pi ^ 2 * δ ^ (1 / 2 : ℝ) * c₂ / (8 * M₂) := min_le_left _ _
    calc c * (q : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ (Real.pi ^ 2 * δ ^ (1 / 2 : ℝ) * c₂ / (8 * M₂)) * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = ((Real.pi ^ 2 * δ ^ (1 / 2 : ℝ) * c₂ / 8) * (q : ℝ) ^ (-(3 / 2 : ℝ))) / M₂ := by ring
      _ ≤ |∫ t in (-1 : ℝ)..1, riemannFunc (x₀ + h * t) * iteratedDeriv 2 bumpPhi t| / M₂ :=
          div_le_div_of_nonneg_right hI2_lb hM2.le
      _ ≤ |riemannFunc y - riemannFunc x₀| := hy_bd
  · have hgp := tsum_gauss_poisson (j := 3) (Or.inr rfl) hq m hm hδ0 hK₀₃ hK₁₃ hbd0₃ hbd₃
    let Z₃ : ℂ := ∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I *
      (((m : ℝ) * (k : ℝ) ^ 2) / (q : ℝ))) * testF 3 δ ((k : ℝ) / q)
    have hre_diff : |(Z₃ - 𝓕 (testF 3 δ) 0 * G₀).re| ≤
        Real.sqrt q * δ ^ (-(5 / 2 : ℝ)) * (c₃ / 4) := by
      have h1 := (Complex.abs_re_le_norm _).trans hgp
      rw [show -((2 * (3 : ℕ) - 1 : ℝ)) / 2 = -(5 / 2 : ℝ) by norm_num] at h1
      exact h1.trans (by gcongr)
    have hF0_eq : 𝓕 (testF 3 δ) 0 = ((δ ^ (-(5 / 2 : ℝ)) * c₃ : ℝ) : ℂ) := by
      rw [fourier_testF_eq (by norm_num) hδ0 0, zero_div,
        show -((2 * (3 : ℕ) - 1 : ℝ)) / 2 = -(5 / 2 : ℝ) by norm_num]
      apply Complex.ext
      · simp [c₃]
      · simp [him3]
    have hZ3_re : δ ^ (-(5 / 2 : ℝ)) * c₃ * Real.sqrt q / 4 ≤ |Z₃.re| := by
      have hfg : (𝓕 (testF 3 δ) 0 * G₀).re = δ ^ (-(5 / 2 : ℝ)) * c₃ * G₀.re := by
        rw [hF0_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have htri : |(𝓕 (testF 3 δ) 0 * G₀).re| - |(Z₃ - 𝓕 (testF 3 δ) 0 * G₀).re| ≤ |Z₃.re| := by
        have h := abs_sub_abs_le_abs_sub (𝓕 (testF 3 δ) 0 * G₀).re Z₃.re
        rw [Complex.sub_re, abs_sub_comm] at hre_diff ⊢; linarith
      have hlb : δ ^ (-(5 / 2 : ℝ)) * c₃ * ((1 / 2 : ℝ) * Real.sqrt q) ≤
          |(𝓕 (testF 3 δ) 0 * G₀).re| := by
        rw [hfg, abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left hre_ge (by positivity)
      linarith
    have hI3_eq := riemann_pair_bump_eq (j := 3) (Or.inr rfl) hq.pos m hδ0
    simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hI3_eq
    have hI3_lb : (Real.pi ^ 3 * δ ^ (1 / 2 : ℝ) * c₃ / 8) * (q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        |∫ t in (-1 : ℝ)..1, riemannFunc (x₀ + h * t) * iteratedDeriv 3 bumpPhi t| := by
      rw [hI3_eq, abs_mul, abs_of_pos (by positivity)]
      have hq_pow : Real.sqrt q / (q : ℝ) ^ 2 = (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_sub hq0]; norm_num
      have hδ_pow : δ ^ (3 : ℝ) * δ ^ (-(5 / 2 : ℝ)) = δ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hδ0]; norm_num
      have hδ3 : δ ^ (3 : ℝ) = δ ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h_alg : (Real.pi ^ 3 * δ ^ (1 / 2 : ℝ) * c₃ / 8) * (q : ℝ) ^ (-(3 / 2 : ℝ)) =
          (Real.pi ^ 3 * δ ^ 3 / (2 * (q : ℝ) ^ 2)) *
            (δ ^ (-(5 / 2 : ℝ)) * c₃ * Real.sqrt q / 4) := by
        rw [← hq_pow, ← hδ_pow, hδ3]; ring
      rw [h_alg]
      exact mul_le_mul_of_nonneg_left hZ3_re (by positivity)
    obtain ⟨y, hy_mem, hy_bd⟩ := hosc_pair 3 M₃ rfl hM3 (by norm_num)
    refine ⟨y, hy_mem, ?_⟩
    have hc_le : c ≤ Real.pi ^ 3 * δ ^ (1 / 2 : ℝ) * c₃ / (8 * M₃) := min_le_right _ _
    calc c * (q : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ (Real.pi ^ 3 * δ ^ (1 / 2 : ℝ) * c₃ / (8 * M₃)) * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = ((Real.pi ^ 3 * δ ^ (1 / 2 : ℝ) * c₃ / 8) * (q : ℝ) ^ (-(3 / 2 : ℝ))) / M₃ := by ring
      _ ≤ |∫ t in (-1 : ℝ)..1, riemannFunc (x₀ + h * t) * iteratedDeriv 3 bumpPhi t| / M₃ :=
          div_le_div_of_nonneg_right hI3_lb hM3.le
      _ ≤ |riemannFunc y - riemannFunc x₀| := hy_bd

private lemma coprimePairs_slice_card (L d : ℕ) (hd3 : 3 ≤ d) :
    let U := (Finset.Ioc (2 * L) (4 * L) ×ˢ Finset.Ioo 0 (4 * L)).filter
      fun p ↦ Odd p.1 ∧ p.2 < p.1
    let slice := U.filter fun p ↦ d ∣ p.1 ∧ d ∣ p.2
    slice.card ≤ (L / d + 2) * (4 * L / d) := by
  intro U slice
  let s₀ : ℕ := ((2 * L) / d) / 2
  let Q := Finset.Icc s₀ (s₀ + L / d + 1) ×ˢ Finset.Ioo 0 (4 * L / d + 1)
  have hmem_slice : ∀ a b, (a, b) ∈ (slice : Set (ℕ × ℕ)) ↔
      2 * L < a ∧ a ≤ 4 * L ∧ 0 < b ∧ b < 4 * L ∧ Odd a ∧ b < a ∧ d ∣ a ∧ d ∣ b :=
    fun a b ↦ by simp [slice, U, and_assoc]
  have hinj : slice.card ≤ Q.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ ((p.1 / d - 1) / 2, p.2 / d)) ?_ ?_
    · intro p hp
      rcases p with ⟨q, m⟩
      obtain ⟨hq1, hq2, hm1, hm2, hodd, hlt, ⟨r, hr⟩, ⟨k, hk⟩⟩ := (hmem_slice q m).mp hp
      rcases Nat.Odd.of_mul_right (hr ▸ hodd) with ⟨s, hs⟩
      have hq_eq : q = d * (2 * s + 1) := by rw [hr, hs]
      have hq1' : 2 * L < d * (2 * s + 1) := hq_eq ▸ hq1
      have hq2' : d * (2 * s + 1) ≤ 4 * L := hq_eq ▸ hq2
      have hm1' : 0 < d * k := hk ▸ hm1
      have hm2' : d * k < 4 * L := hk ▸ hm2
      have hmod := Nat.div_add_mod ((2 * L) / d) 2
      have hmlt := Nat.mod_lt ((2 * L) / d) (by norm_num : 0 < 2)
      have hs_ge : s₀ ≤ s := by
        have h2 : (2 * L) / d ≤ 2 * s + 1 := Nat.div_le_of_le_mul (by linarith)
        dsimp only [s₀]; omega
      have hs_le : s ≤ s₀ + L / d + 1 := by
        have h2 : 2 * s + 1 ≤ (4 * L) / d :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        have h4 : 4 * L < d * (2 * (L / d) + (2 * L) / d + 3) := by
          have ha := Nat.lt_mul_div_succ (2 * L) (by omega : 0 < d)
          have hb := Nat.lt_mul_div_succ L (by omega : 0 < d)
          nlinarith
        have h3 : (4 * L) / d ≤ 2 * (L / d) + (2 * L) / d + 2 := by
          by_contra hnot; push Not at hnot
          have : d * (2 * (L / d) + (2 * L) / d + 3) ≤ d * ((4 * L) / d) :=
            Nat.mul_le_mul_left d hnot
          have hmul : d * ((4 * L) / d) ≤ 4 * L := Nat.mul_div_le (4 * L) d
          linarith
        have hmod' : 2 * s₀ + (2 * L) / d % 2 = (2 * L) / d := hmod
        have h5 : 2 * s + 1 ≤ 2 * (L / d) + (2 * s₀ + 1) + 2 := by linarith [h2, h3, hmod', hmlt]
        omega
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hm1'
      have hk_lt : k < 4 * L / d + 1 := by
        have h2 : k ≤ 4 * L / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        omega
      simp only [Q, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioo]
      rw [hq_eq, hk, Nat.mul_div_cancel_left _ (by omega : 0 < d),
        Nat.mul_div_cancel_left _ (by omega : 0 < d)]
      simpa only [Nat.add_sub_cancel, show (2 * s) / 2 = s by omega] using
        ⟨⟨hs_ge, hs_le⟩, ⟨hk_pos, hk_lt⟩⟩
    · intro p₁ hp₁ p₂ hp₂ h
      rcases p₁ with ⟨q₁, m₁⟩
      rcases p₂ with ⟨q₂, m₂⟩
      obtain ⟨_, _, _, _, hodd₁, _, hdq₁, hdm₁⟩ := (hmem_slice q₁ m₁).mp hp₁
      obtain ⟨_, _, _, _, hodd₂, _, hdq₂, hdm₂⟩ := (hmem_slice q₂ m₂).mp hp₂
      rcases hdq₁ with ⟨r₁, hr₁⟩
      rcases hdm₁ with ⟨k₁, hk₁⟩
      rcases hdq₂ with ⟨r₂, hr₂⟩
      rcases hdm₂ with ⟨k₂, hk₂⟩
      rcases Nat.Odd.of_mul_right (hr₁ ▸ hodd₁) with ⟨s₁, hs₁⟩
      rcases Nat.Odd.of_mul_right (hr₂ ▸ hodd₂) with ⟨s₂, hs₂⟩
      have hq1_eq : q₁ = d * (2 * s₁ + 1) := by rw [hr₁, hs₁]
      have hq2_eq : q₂ = d * (2 * s₂ + 1) := by rw [hr₂, hs₂]
      dsimp only at h
      rw [hq1_eq, hk₁, hq2_eq, hk₂,
        Nat.mul_div_cancel_left (2 * s₁ + 1) (by omega : 0 < d),
        Nat.mul_div_cancel_left k₁ (by omega : 0 < d),
        Nat.mul_div_cancel_left (2 * s₂ + 1) (by omega : 0 < d),
        Nat.mul_div_cancel_left k₂ (by omega : 0 < d)] at h
      simp only [Prod.mk.injEq] at h
      have hs_eq : s₁ = s₂ := by omega
      have hk_eq : k₁ = k₂ := h.2
      exact Prod.ext (by rw [hq1_eq, hq2_eq, hs_eq]) (by rw [hk₁, hk₂, hk_eq])
  refine hinj.trans_eq ?_
  simp only [Q, Finset.card_product, Nat.card_Icc, Nat.card_Ioo]
  have h1 : s₀ + L / d + 1 + 1 - s₀ = L / d + 2 := by
    rw [show s₀ + L / d + 1 + 1 = s₀ + (L / d + 2) by ring]
    exact Nat.add_sub_cancel_left s₀ _
  have h2 : 4 * L / d + 1 - 0 - 1 = 4 * L / d := by rw [Nat.sub_zero, Nat.add_sub_cancel]
  rw [h1, h2]

private lemma coprimePairs_inv_sq_sum_le (L : ℕ) :
    ∑ d ∈ (Finset.Icc 3 (4 * L)).filter Odd, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 5 / 18 := by
  let D := (Finset.Icc 3 (4 * L)).filter Odd
  let T := (Finset.Icc 2 (2 * L)).image fun k ↦ 2 * k + 1
  have hsub : D ⊆ insert 3 T := by
    intro d hd
    simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd.2 with ⟨k, rfl⟩
    rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hk2
    · exact Finset.mem_insert_self 3 T
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨k, Finset.mem_Icc.mpr ⟨hk2, by omega⟩, rfl⟩)
  have h3_not : 3 ∉ T := by
    intro h3
    rcases Finset.mem_image.mp h3 with ⟨k, hk, heq⟩
    have := (Finset.mem_Icc.mp hk).1; omega
  have htel : ∀ k ∈ Finset.Icc 2 (2 * L),
      (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤
        (1 / 2 : ℝ) * (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) := fun k hk ↦ by
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      show ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
      div_sub_div _ _ (by linarith) (by linarith),
      mul_div_assoc', one_mul,
      div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith))]
    nlinarith
  have hind : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.Ico 2 n,
      (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) =
        1 / 3 - 1 / ((2 * n - 1 : ℕ) : ℝ) := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, ih]
      have heq1 : ((2 * (n + 1) - 1 : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * (n + 1) - 1 = 2 * n + 1)
      rw [heq1]; ring
  have htail : ∑ k ∈ Finset.Icc 2 (2 * L), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 6 := by
    by_cases hL0 : L = 0
    · subst hL0; simp
    · have hsum_tel : ∑ k ∈ Finset.Icc 2 (2 * L),
          (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) =
            1 / 3 - 1 / ((4 * L + 1 : ℕ) : ℝ) := by
        change ∑ k ∈ Finset.Ico 2 (2 * L + 1), _ = _
        have h := hind (2 * L + 1) (by omega)
        rwa [show 2 * (2 * L + 1) - 1 = 4 * L + 1 by omega] at h
      calc ∑ k ∈ Finset.Icc 2 (2 * L), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.Icc 2 (2 * L),
              (1 / 2 : ℝ) * (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum htel
        _ = (1 / 2 : ℝ) * (1 / 3 - 1 / ((4 * L + 1 : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum, hsum_tel]
        _ ≤ 1 / 6 := by
            have hpos : (0 : ℝ) ≤ 1 / ((4 * L + 1 : ℕ) : ℝ) := by positivity
            linarith
  calc ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2
      ≤ ∑ d ∈ insert 3 T, (1 : ℝ) / (d : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (1 : ℝ) / ((3 : ℕ) : ℝ) ^ 2 + ∑ d ∈ T, (1 : ℝ) / (d : ℝ) ^ 2 :=
        Finset.sum_insert h3_not
    _ = 1 / 9 + ∑ k ∈ Finset.Icc 2 (2 * L), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_image fun a _ b _ hab ↦ by omega]; norm_num
    _ ≤ 1 / 9 + 1 / 6 := add_le_add le_rfl htail
    _ = 5 / 18 := by norm_num

private lemma coprimePairs_err_sum_le {L : ℕ} (hL : 10000 ≤ L) :
    ∑ d ∈ (Finset.Icc 3 (4 * L)).filter Odd, (8 * (L : ℝ) / (d : ℝ)) ≤ 0.34 * (L : ℝ) ^ 2 := by
  let D := (Finset.Icc 3 (4 * L)).filter Odd
  let S : ℕ := Nat.sqrt (4 * L)
  have hS_sq : S ^ 2 ≤ 4 * L := by rw [sq]; exact Nat.sqrt_le (4 * L)
  have hS_gt : 4 * L < (S + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (4 * L)
  have hS_ge : 199 ≤ S := by nlinarith
  have hS_le : (S : ℝ) ≤ (L : ℝ) / 50 := by
    have h1 : (S : ℝ) ^ 2 ≤ 4 * (L : ℝ) := by exact_mod_cast hS_sq
    have hL_r : (10000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith
  have hsub : D ⊆ Finset.Icc 1 S ∪ Finset.Icc (S + 1) (4 * L) := by
    intro d hd
    have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    rcases le_or_gt d S with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨h, hmem.2⟩)
  have hsum1 : ∑ d ∈ Finset.Icc 1 S, (8 * (L : ℝ) / (d : ℝ)) ≤ 8 * (L : ℝ) * (S : ℝ) := by
    calc ∑ d ∈ Finset.Icc 1 S, (8 * (L : ℝ) / (d : ℝ))
        ≤ ∑ _ ∈ Finset.Icc 1 S, (8 * (L : ℝ)) := Finset.sum_le_sum fun d hd ↦ by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          exact div_le_self (by positivity) hd1
      _ = (S : ℝ) * (8 * (L : ℝ)) := by simp [Nat.card_Icc]
      _ = 8 * (L : ℝ) * (S : ℝ) := by ring
  have hsum2 : ∑ d ∈ Finset.Icc (S + 1) (4 * L), (8 * (L : ℝ) / (d : ℝ)) ≤
      (4 * (L : ℝ)) * (8 * (L : ℝ) / 199) := by
    calc ∑ d ∈ Finset.Icc (S + 1) (4 * L), (8 * (L : ℝ) / (d : ℝ))
        ≤ ∑ _ ∈ Finset.Icc (S + 1) (4 * L), (8 * (L : ℝ) / 199) :=
          Finset.sum_le_sum fun d hd ↦ by
            have hd1 : (199 : ℝ) ≤ (d : ℝ) := by
              have := (Finset.mem_Icc.mp hd).1; exact_mod_cast (by omega : 199 ≤ d)
            exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hd1
      _ ≤ (4 * (L : ℝ)) * (8 * (L : ℝ) / 199) := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by omega : 4 * L + 1 - (S + 1) ≤ 4 * L)
  have h_union : ∑ d ∈ Finset.Icc 1 S ∪ Finset.Icc (S + 1) (4 * L), (8 * (L : ℝ) / (d : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 S, (8 * (L : ℝ) / (d : ℝ))) +
        ∑ d ∈ Finset.Icc (S + 1) (4 * L), (8 * (L : ℝ) / (d : ℝ)) := by
    have hi := Finset.sum_union_inter (s₁ := Finset.Icc 1 S) (s₂ := Finset.Icc (S + 1) (4 * L))
      (f := fun d ↦ (8 * (L : ℝ) / (d : ℝ)))
    have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 S ∩ Finset.Icc (S + 1) (4 * L), (8 * (L : ℝ) / (d : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  calc ∑ d ∈ D, (8 * (L : ℝ) / (d : ℝ))
      ≤ ∑ d ∈ Finset.Icc 1 S ∪ Finset.Icc (S + 1) (4 * L), (8 * (L : ℝ) / (d : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ (∑ d ∈ Finset.Icc 1 S, (8 * (L : ℝ) / (d : ℝ))) +
          ∑ d ∈ Finset.Icc (S + 1) (4 * L), (8 * (L : ℝ) / (d : ℝ)) := h_union
    _ ≤ 8 * (L : ℝ) * (S : ℝ) + (4 * (L : ℝ)) * (8 * (L : ℝ) / 199) := add_le_add hsum1 hsum2
    _ ≤ 8 * (L : ℝ) * ((L : ℝ) / 50) + (4 * (L : ℝ)) * (8 * (L : ℝ) / 199) := by gcongr
    _ ≤ 0.34 * (L : ℝ) ^ 2 := by nlinarith

private lemma coprimePairs_card_ge {L : ℕ} (hL : 10000 ≤ L) :
    let pairs := (Finset.Ioc (2 * L) (4 * L) ×ˢ Finset.Ioo 0 (4 * L)).filter
      fun p ↦ Odd p.1 ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1
    (L : ℝ) ^ 2 / 2 ≤ (pairs.card : ℝ) := by
  intro pairs
  let U := (Finset.Ioc (2 * L) (4 * L) ×ˢ Finset.Ioo 0 (4 * L)).filter
    fun p ↦ Odd p.1 ∧ p.2 < p.1
  have hU_ge : 2 * L ^ 2 ≤ U.card := by
    let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (2 * L + 2 * p.1 + 1, p.2 + 1)
    have hmap : (Finset.range L ×ˢ Finset.range (2 * L)).card ≤ U.card := by
      refine Finset.card_le_card_of_injOn f (fun ⟨i, j⟩ hij ↦ ?_) fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h ↦ ?_
      · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hij
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc,
          Finset.mem_Ioo, f, U]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨L + i, by ring⟩, by omega⟩
      · simp only [Prod.mk.injEq, f] at h
        ext <;> omega
    simpa [Finset.card_product, Finset.card_range, show L * (2 * L) = 2 * L ^ 2 by ring] using hmap
  let bad := U.filter fun p ↦ ¬ Nat.Coprime p.2 p.1
  have hU_split : pairs.card + bad.card = U.card := by
    simpa [pairs, bad, U, Finset.filter_filter, and_assoc] using
      Finset.card_filter_add_card_filter_not (s := U) (p := fun p ↦ Nat.Coprime p.2 p.1)
  let D : Finset ℕ := (Finset.Icc 3 (4 * L)).filter Odd
  let slice : ℕ → Finset (ℕ × ℕ) := fun d ↦ U.filter fun p ↦ d ∣ p.1 ∧ d ∣ p.2
  have hbad_sub : bad ⊆ D.biUnion slice := by
    intro p hp
    simp only [bad, U, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioo] at hp
    let d := Nat.gcd p.2 p.1
    have hd_ne : d ≠ 1 := hp.2
    have hd_dvd1 : d ∣ p.1 := Nat.gcd_dvd_right p.2 p.1
    have hd_dvd2 : d ∣ p.2 := Nat.gcd_dvd_left p.2 p.1
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right p.2 (by omega)
    have hd_odd : Odd d := hp.1.2.1.of_dvd_nat hd_dvd1
    have hd_ne2 : d ≠ 2 := fun h2 ↦ by rw [h2] at hd_odd; exact (by decide : ¬ Odd 2) hd_odd
    have hd_ge3 : 3 ≤ d := by omega
    have hd_le : d ≤ 4 * L := (Nat.le_of_dvd (by omega) hd_dvd1).trans hp.1.1.1.2
    have hpU : p ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr hp.1.1.1, Finset.mem_Ioo.mpr hp.1.1.2⟩,
       hp.1.2⟩
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_ge3, hd_le⟩,
      hd_odd⟩, Finset.mem_filter.mpr ⟨hpU, hd_dvd1, hd_dvd2⟩⟩
  have h1 : (bad.card : ℝ) ≤ ∑ d ∈ D, ((slice d).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
  have h2 : ∑ d ∈ D, ((slice d).card : ℝ) ≤
      ∑ d ∈ D, (4 * (L : ℝ) ^ 2 / (d : ℝ) ^ 2 + 8 * (L : ℝ) / (d : ℝ)) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd3 : 3 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_pos : (0 : ℝ) < d := by positivity
    have hsc : ((slice d).card : ℝ) ≤ ((L / d : ℕ) + 2 : ℝ) * ((4 * L / d : ℕ) : ℝ) := by
      exact_mod_cast coprimePairs_slice_card L d hd3
    have hdiv1 : ((L / d : ℕ) : ℝ) ≤ (L : ℝ) / (d : ℝ) := Nat.cast_div_le
    have hdiv2 : ((4 * L / d : ℕ) : ℝ) ≤ 4 * (L : ℝ) / (d : ℝ) := by
      exact_mod_cast (Nat.cast_div_le (m := 4 * L) (n := d) (α := ℝ))
    calc ((slice d).card : ℝ)
        ≤ ((L / d : ℕ) + 2 : ℝ) * ((4 * L / d : ℕ) : ℝ) := hsc
      _ ≤ ((L : ℝ) / d + 2) * (4 * (L : ℝ) / d) := by gcongr
      _ = 4 * (L : ℝ) ^ 2 / (d : ℝ) ^ 2 + 8 * (L : ℝ) / (d : ℝ) := by ring
  have hbad_bd : (bad.card : ℝ) ≤ (10 / 9 : ℝ) * (L : ℝ) ^ 2 + 0.34 * (L : ℝ) ^ 2 := by
    calc (bad.card : ℝ)
        ≤ ∑ d ∈ D, (4 * (L : ℝ) ^ 2 / (d : ℝ) ^ 2 + 8 * (L : ℝ) / (d : ℝ)) := h1.trans h2
      _ = 4 * (L : ℝ) ^ 2 * (∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2) +
            ∑ d ∈ D, (8 * (L : ℝ) / (d : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 4 * (L : ℝ) ^ 2 * (5 / 18) + 0.34 * (L : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (coprimePairs_inv_sq_sum_le L) (by positivity))
            (coprimePairs_err_sum_le hL)
      _ = (10 / 9 : ℝ) * (L : ℝ) ^ 2 + 0.34 * (L : ℝ) ^ 2 := by ring
  have hpairs_r : (pairs.card : ℝ) + (bad.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hU_split
  have hU_r : 2 * (L : ℝ) ^ 2 ≤ (U.card : ℝ) := by exact_mod_cast hU_ge
  linarith

theorem not_hasFinitePVariationOn_riemannFunc_of_lt {p : ℝ} (hp1 : 0 < p) (hp2 : p < 4 / 3) :
    ¬ HasFinitePVariationOn p riemannFunc (Icc 0 2) := by
  intro hf
  obtain ⟨δ, c, hδ0, hδ8, hc0, hosc⟩ := riemannFunc_local_osc_lb
  let V : ℝ := pVariationSeminorm p riemannFunc (Icc 0 2) ^ p
  have hV0 : 0 ≤ V := Real.rpow_nonneg (pVariationSeminorm_nonneg _ _ _) p
  have hpow_lim : Tendsto (fun L : ℕ ↦ ((L : ℝ) ^ (2 - 3 * p / 2))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 2 - 3 * p / 2)).comp tendsto_natCast_atTop_atTop
  have hC_pos : 0 < (c ^ p / (2 * (4 : ℝ) ^ (3 * p / 2))) := by positivity
  rw [Filter.tendsto_atTop_atTop] at hpow_lim
  obtain ⟨L₀, hL₀⟩ := hpow_lim ((V + 1) / (c ^ p / (2 * (4 : ℝ) ^ (3 * p / 2))))
  let L : ℕ := max 10000 L₀
  have hL_ge : 10000 ≤ L := le_max_left _ _
  have hL_ge0 : L₀ ≤ L := le_max_right _ _
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  let pairs := (Finset.Ioc (2 * L) (4 * L) ×ˢ Finset.Ioo 0 (4 * L)).filter
    fun pt ↦ Odd pt.1 ∧ pt.2 < pt.1 ∧ Nat.Coprime pt.2 pt.1
  have hcard : (L : ℝ) ^ 2 / 2 ≤ (pairs.card : ℝ) := coprimePairs_card_ge hL_ge
  let rats : Finset ℚ := pairs.image fun pt ↦ (pt.2 : ℚ) / pt.1
  have hinj_rat : Set.InjOn (fun pt : ℕ × ℕ ↦ (pt.2 : ℚ) / pt.1) pairs := by
    intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc,
      Finset.mem_Ioo] at hp₁ hp₂
    have hq₁ : (0 : ℚ) < p₁.1 := by exact_mod_cast (by omega : 0 < p₁.1)
    have hq₂ : (0 : ℚ) < p₂.1 := by exact_mod_cast (by omega : 0 < p₂.1)
    have hmul : p₁.2 * p₂.1 = p₂.2 * p₁.1 := by
      have hq : ((p₁.2 : ℚ) * p₂.1) = (p₂.2 : ℚ) * p₁.1 := (div_eq_div_iff hq₁.ne' hq₂.ne').mp h
      exact_mod_cast hq
    have hd1 : p₁.1 ∣ p₂.1 := hp₁.2.2.2.symm.dvd_of_dvd_mul_left ⟨p₂.2, by rw [hmul, mul_comm]⟩
    have hd2 : p₂.1 ∣ p₁.1 := hp₂.2.2.2.symm.dvd_of_dvd_mul_left ⟨p₁.2, by rw [← hmul, mul_comm]⟩
    have hq_eq : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
    have hm_eq : p₁.2 = p₂.2 := Nat.mul_right_cancel (by omega : 0 < p₁.1) (hq_eq ▸ hmul)
    exact Prod.ext hq_eq hm_eq
  have hrats_card : rats.card = pairs.card := Finset.card_image_of_injOn hinj_rat
  let ls : List ℚ := rats.sort (· ≤ ·)
  let M : ℕ := ls.length
  have hM_eq : M = pairs.card := by simp [M, ls, hrats_card]
  have hmem_pair : ∀ r ∈ rats, ∃ pt ∈ pairs, (pt.2 : ℚ) / pt.1 = r := fun r hr ↦
    Finset.mem_image.mp hr
  have hls_pair : ∀ (k : ℕ) (hk : k < M), ∃ pt ∈ pairs, (pt.2 : ℚ) / pt.1 = ls[k]'hk :=
    fun k hk ↦ by
      have hmem : ls[k]'hk ∈ ls := List.getElem_mem hk
      exact hmem_pair _ ((Finset.mem_sort _).mp hmem)
  have hchoose : ∀ k : ℕ, ∃ (q m : ℕ) (y : ℝ),
      (∀ hk : k < M, (q, m) ∈ pairs ∧ ((m : ℚ) / q = ls[k]) ∧
        y ∈ Icc (2 * (m : ℝ) / q - δ / (q : ℝ) ^ 2) (2 * (m : ℝ) / q + δ / (q : ℝ) ^ 2) ∧
        c * (q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ |riemannFunc y - riemannFunc (2 * (m : ℝ) / q)|) := by
    intro k
    by_cases hk : k < M
    · obtain ⟨⟨q, m⟩, hmem, hrat⟩ := hls_pair k hk
      have hqm := Finset.mem_filter.mp hmem
      obtain ⟨y, hy_mem, hy_lb⟩ := hosc q m hqm.2.1 hqm.2.2.2
      exact ⟨q, m, y, fun _ ↦ ⟨hmem, hrat, hy_mem, hy_lb⟩⟩
    · exact ⟨1, 1, 0, fun h ↦ absurd h hk⟩
  choose Q Rm Y hQ using hchoose
  let X : ℕ → ℝ := fun k ↦ 2 * (Rm k : ℝ) / (Q k : ℝ)
  let A : ℕ → ℝ := fun k ↦ X k - δ / (Q k : ℝ) ^ 2
  let B : ℕ → ℝ := fun k ↦ X k + δ / (Q k : ℝ) ^ 2
  have hAB_mem : ∀ k < M, A k ∈ Icc (0 : ℝ) 2 ∧ B k ∈ Icc (0 : ℝ) 2 := fun k hk ↦ by
    obtain ⟨hmem, _, _, _⟩ := hQ k hk
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioo]
      at hmem
    have hq0 : (1 : ℝ) ≤ (Q k : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q k)
    have hq_pos : (0 : ℝ) < (Q k : ℝ) := by linarith
    have hm1 : (1 : ℝ) ≤ (Rm k : ℝ) := by exact_mod_cast (by omega : 1 ≤ Rm k)
    have hmq : (Rm k : ℝ) ≤ (Q k : ℝ) - 1 := by
      have h1 : 1 ≤ Q k := by omega
      rw [← Nat.cast_one, ← Nat.cast_sub h1]
      exact_mod_cast (by omega : Rm k ≤ Q k - 1)
    have h1 : 0 ≤ A k := by
      dsimp only [A, X]
      have hδ_q : δ / (Q k : ℝ) ≤ 1 / 8 := (div_le_self (by positivity) hq0).trans hδ8
      have hnum : 0 ≤ 2 * (Rm k : ℝ) - δ / (Q k : ℝ) := by linarith
      have heq : 2 * (Rm k : ℝ) / (Q k : ℝ) - δ / (Q k : ℝ) ^ 2 =
          (2 * (Rm k : ℝ) - δ / (Q k : ℝ)) / (Q k : ℝ) := by field_simp [hq_pos.ne']
      rw [heq]; exact div_nonneg hnum hq_pos.le
    have h2 : B k ≤ 2 := by
      dsimp only [B, X]
      have hle : δ / (Q k : ℝ) ^ 2 ≤ 2 / (Q k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hle2 : 2 * (Rm k : ℝ) / (Q k : ℝ) + 2 / (Q k : ℝ) ≤ 2 := by
        rw [← add_div, div_le_iff₀ (by positivity)]; linarith
      linarith
    have hAB_le : A k ≤ B k := by
      dsimp only [A, B]; linarith [show 0 ≤ δ / (Q k : ℝ) ^ 2 by positivity]
    exact ⟨⟨h1, hAB_le.trans h2⟩, ⟨h1.trans hAB_le, h2⟩⟩
  have hstep_sep : ∀ k, k + 1 < M → B k ≤ A (k + 1) := fun k hk1 ↦ by
    have hk : k < M := Nat.lt_of_succ_lt hk1
    obtain ⟨hmem1, hrat1, _, _⟩ := hQ k hk
    obtain ⟨hmem2, hrat2, _, _⟩ := hQ (k + 1) hk1
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioo]
      at hmem1 hmem2
    have hlt_rat : ((Rm k : ℚ) / (Q k : ℚ)) < ((Rm (k + 1) : ℚ) / (Q (k + 1) : ℚ)) := by
      rw [hrat1, hrat2]
      exact (Finset.sortedLT_sort rats).getElem_lt_getElem_iff.mpr (by omega)
    have hq1_pos : (0 : ℝ) < Q k := by exact_mod_cast (by omega : 0 < Q k)
    have hq2_pos : (0 : ℝ) < Q (k + 1) := by exact_mod_cast (by omega : 0 < Q (k + 1))
    have hq1_le : (Q k : ℝ) ≤ 4 * L := by exact_mod_cast hmem1.1.1.2
    have hq2_le : (Q (k + 1) : ℝ) ≤ 4 * L := by exact_mod_cast hmem2.1.1.2
    have hq1_gt : 2 * (L : ℝ) < Q k := by exact_mod_cast hmem1.1.1.1
    have hq2_gt : 2 * (L : ℝ) < Q (k + 1) := by exact_mod_cast hmem2.1.1.1
    have hnum_lt : (Rm k : ℤ) * (Q (k + 1) : ℤ) < (Rm (k + 1) : ℤ) * (Q k : ℤ) := by
      have hq : ((Rm k : ℚ) * (Q (k + 1) : ℚ)) < (Rm (k + 1) : ℚ) * (Q k : ℚ) := by
        rwa [div_lt_div_iff₀ (by exact_mod_cast (by omega : 0 < Q k))
          (by exact_mod_cast (by omega : 0 < Q (k + 1)))] at hlt_rat
      exact_mod_cast hq
    have hnum_ge1 : (1 : ℝ) ≤ (Rm (k + 1) : ℝ) * (Q k : ℝ) - (Rm k : ℝ) * (Q (k + 1) : ℝ) := by
      exact_mod_cast
        (by omega : (1 : ℤ) ≤ (Rm (k + 1) : ℤ) * (Q k : ℤ) - (Rm k : ℤ) * (Q (k + 1) : ℤ))
    have hgap : 1 / (8 * (L : ℝ) ^ 2) ≤ X (k + 1) - X k := by
      have h1 : X (k + 1) - X k =
          2 * ((Rm (k + 1) : ℝ) * (Q k : ℝ) - (Rm k : ℝ) * (Q (k + 1) : ℝ)) /
            ((Q k : ℝ) * (Q (k + 1) : ℝ)) := by
        dsimp only [X]; field_simp [hq1_pos.ne', hq2_pos.ne']
      rw [h1]
      calc 1 / (8 * (L : ℝ) ^ 2) = 2 * 1 / ((4 * (L : ℝ)) * (4 * (L : ℝ))) := by ring
        _ ≤ 2 * ((Rm (k + 1) : ℝ) * (Q k : ℝ) - (Rm k : ℝ) * (Q (k + 1) : ℝ)) /
              ((Q k : ℝ) * (Q (k + 1) : ℝ)) := by gcongr
    have hrad : δ / (Q k : ℝ) ^ 2 + δ / (Q (k + 1) : ℝ) ^ 2 ≤ 1 / (16 * (L : ℝ) ^ 2) := by
      calc δ / (Q k : ℝ) ^ 2 + δ / (Q (k + 1) : ℝ) ^ 2
          ≤ (1 / 8) / (2 * (L : ℝ)) ^ 2 + (1 / 8) / (2 * (L : ℝ)) ^ 2 := by gcongr
        _ = 1 / (16 * (L : ℝ) ^ 2) := by ring
    have h16_8 : 1 / (16 * (L : ℝ) ^ 2) ≤ 1 / (8 * (L : ℝ) ^ 2) := by gcongr; norm_num
    dsimp only [A, B]; linarith
  let u : ℕ → ℝ := fun i ↦
    if i < 2 * M then
      if i % 2 = 0 then min (X (i / 2)) (Y (i / 2)) else max (X (i / 2)) (Y (i / 2))
    else 2
  have hu_mem : ∀ i ≤ 2 * M, u i ∈ Icc (0 : ℝ) 2 := fun i hi ↦ by
    dsimp only [u]
    split_ifs with hlt hev
    · have hk : i / 2 < M := by omega
      obtain ⟨_, _, hy_mem, _⟩ := hQ (i / 2) hk
      obtain ⟨hA, hB⟩ := hAB_mem (i / 2) hk
      have hX_mem : X (i / 2) ∈ Icc (A (i / 2)) (B (i / 2)) :=
        ⟨by dsimp [A]; linarith [show 0 ≤ δ / (Q (i / 2) : ℝ) ^ 2 by positivity],
          by dsimp [B]; linarith [show 0 ≤ δ / (Q (i / 2) : ℝ) ^ 2 by positivity]⟩
      have hmin : min (X (i / 2)) (Y (i / 2)) ∈ Icc (A (i / 2)) (B (i / 2)) :=
        ⟨le_min hX_mem.1 hy_mem.1, min_le_of_left_le hX_mem.2⟩
      exact ⟨hA.1.trans hmin.1, hmin.2.trans hB.2⟩
    · have hk : i / 2 < M := by omega
      obtain ⟨_, _, hy_mem, _⟩ := hQ (i / 2) hk
      obtain ⟨hA, hB⟩ := hAB_mem (i / 2) hk
      have hX_mem : X (i / 2) ∈ Icc (A (i / 2)) (B (i / 2)) :=
        ⟨by dsimp [A]; linarith [show 0 ≤ δ / (Q (i / 2) : ℝ) ^ 2 by positivity],
          by dsimp [B]; linarith [show 0 ≤ δ / (Q (i / 2) : ℝ) ^ 2 by positivity]⟩
      have hmax : max (X (i / 2)) (Y (i / 2)) ∈ Icc (A (i / 2)) (B (i / 2)) :=
        ⟨le_max_of_le_left hX_mem.1, max_le hX_mem.2 hy_mem.2⟩
      exact ⟨hA.1.trans hmax.1, hmax.2.trans hB.2⟩
    · exact ⟨by norm_num, le_rfl⟩
  have hu_step : ∀ i < 2 * M, u i ≤ u (i + 1) := fun i hi ↦ by
    dsimp only [u]
    by_cases hev : i % 2 = 0
    · have hi1 : i + 1 < 2 * M := by omega
      have hodd : (i + 1) % 2 ≠ 0 := by omega
      have hdiv : (i + 1) / 2 = i / 2 := by omega
      simp only [hi, hi1, hev, hodd, hdiv, ↓reduceIte, min_le_max]
    · have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
      have h_max_le : max (X (i / 2)) (Y (i / 2)) ≤ B (i / 2) := by
        obtain ⟨_, _, hy_mem, _⟩ := hQ (i / 2) (by omega)
        have hX : X (i / 2) ≤ B (i / 2) := by
          dsimp [B]; linarith [show 0 ≤ δ / (Q (i / 2) : ℝ) ^ 2 by positivity]
        exact max_le hX hy_mem.2
      by_cases hi1 : i + 1 < 2 * M
      · have hev1 : (i + 1) % 2 = 0 := by omega
        simp only [hi, hi1, hev, hev1, hdiv, ↓reduceIte]
        have h_min_ge : A (i / 2 + 1) ≤ min (X (i / 2 + 1)) (Y (i / 2 + 1)) := by
          obtain ⟨_, _, hy_mem, _⟩ := hQ (i / 2 + 1) (by omega)
          have hX : A (i / 2 + 1) ≤ X (i / 2 + 1) := by
            dsimp [A]; linarith [show 0 ≤ δ / (Q (i / 2 + 1) : ℝ) ^ 2 by positivity]
          exact le_min hX hy_mem.1
        exact h_max_le.trans ((hstep_sep (i / 2) (by omega)).trans h_min_ge)
      · simp only [hi, hi1, hev, ↓reduceIte]
        exact h_max_le.trans (hAB_mem (i / 2) (by omega)).2.2
  have hu_mono : MonotoneOn u (Iic (2 * M)) := by
    intro a ha b hb hab
    have h_le : ∀ n : ℕ, a ≤ n → n ≤ 2 * M → u a ≤ u n := by
      intro n han hnM
      induction n, han using Nat.le_induction with
      | base => exact le_rfl
      | succ n han ih => exact (ih (Nat.le_of_succ_le hnM)).trans (hu_step n (by omega))
    exact h_le b hab hb
  have hsum_bd := hf.sum_dist_rpow_le hp1 hu_mono hu_mem
  have heven_le :
      ∑ k ∈ Finset.range M, dist (riemannFunc (u (2 * k + 1))) (riemannFunc (u (2 * k))) ^ p ≤
        ∑ i ∈ Finset.range (2 * M), dist (riemannFunc (u (i + 1))) (riemannFunc (u i)) ^ p := by
    have hmap :
        ∑ k ∈ Finset.range M, dist (riemannFunc (u (2 * k + 1))) (riemannFunc (u (2 * k))) ^ p =
          ∑ i ∈ (Finset.range M).image (fun k ↦ 2 * k),
            dist (riemannFunc (u (i + 1))) (riemannFunc (u i)) ^ p := by
      rw [Finset.sum_image fun a _ b _ h ↦ by omega]
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ by positivity)
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  have hterm_lb : ∀ k ∈ Finset.range M,
      c ^ p * (4 * (L : ℝ)) ^ (-(3 * p / 2)) ≤
        dist (riemannFunc (u (2 * k + 1))) (riemannFunc (u (2 * k))) ^ p := fun k hk ↦ by
    have hkM : k < M := Finset.mem_range.mp hk
    obtain ⟨hmem, _, _, hosc_k⟩ := hQ k hkM
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioo]
      at hmem
    have hq_le : (Q k : ℝ) ≤ 4 * L := by exact_mod_cast hmem.1.1.2
    have hq_pos : (0 : ℝ) < Q k := by exact_mod_cast (by omega : 0 < Q k)
    have hu0 : u (2 * k) = min (X k) (Y k) := by
      simp [u, show 2 * k < 2 * M by omega, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    have hu1 : u (2 * k + 1) = max (X k) (Y k) := by
      simp [u, show 2 * k + 1 < 2 * M by omega, show (2 * k + 1) % 2 = 1 by omega,
        show (2 * k + 1) / 2 = k by omega]
    have hdist_eq : dist (riemannFunc (u (2 * k + 1))) (riemannFunc (u (2 * k))) =
        |riemannFunc (Y k) - riemannFunc (X k)| := by
      rw [hu0, hu1, Real.dist_eq]
      rcases le_total (X k) (Y k) with hxy | hyx
      · rw [min_eq_left hxy, max_eq_right hxy]
      · rw [min_eq_right hyx, max_eq_left hyx, abs_sub_comm]
    rw [hdist_eq]
    have hpow_q : (4 * (L : ℝ)) ^ (-(3 * p / 2)) ≤ ((Q k : ℝ) ^ (-(3 / 2 : ℝ))) ^ p := by
      rw [← Real.rpow_mul hq_pos.le, show -(3 / 2 : ℝ) * p = -(3 * p / 2) by ring]
      exact Real.rpow_le_rpow_of_nonpos hq_pos hq_le (by linarith)
    calc c ^ p * (4 * (L : ℝ)) ^ (-(3 * p / 2))
        ≤ c ^ p * ((Q k : ℝ) ^ (-(3 / 2 : ℝ))) ^ p := by gcongr
      _ = (c * (Q k : ℝ) ^ (-(3 / 2 : ℝ))) ^ p := by
          rw [← Real.mul_rpow hc0.le (Real.rpow_nonneg hq_pos.le _)]
      _ ≤ |riemannFunc (Y k) - riemannFunc (X k)| ^ p :=
          Real.rpow_le_rpow (by positivity) hosc_k hp1.le
  have hM_real : (L : ℝ) ^ 2 / 2 ≤ (M : ℝ) := by rw [hM_eq]; exact hcard
  have hchain_lb : (L : ℝ) ^ (2 - 3 * p / 2) * (c ^ p / (2 * (4 : ℝ) ^ (3 * p / 2))) ≤ V := by
    calc (L : ℝ) ^ (2 - 3 * p / 2) * (c ^ p / (2 * (4 : ℝ) ^ (3 * p / 2)))
        = ((L : ℝ) ^ 2 / 2) * (c ^ p * (4 * (L : ℝ)) ^ (-(3 * p / 2))) := by
          rw [Real.mul_rpow (by norm_num) hL_pos.le, Real.rpow_neg hL_pos.le,
            Real.rpow_neg (by norm_num), Real.rpow_sub hL_pos, Real.rpow_two]; ring
      _ ≤ (M : ℝ) * (c ^ p * (4 * (L : ℝ)) ^ (-(3 * p / 2))) := by gcongr
      _ = ∑ _ ∈ Finset.range M, c ^ p * (4 * (L : ℝ)) ^ (-(3 * p / 2)) := by simp
      _ ≤ ∑ k ∈ Finset.range M, dist (riemannFunc (u (2 * k + 1))) (riemannFunc (u (2 * k))) ^ p :=
          Finset.sum_le_sum hterm_lb
      _ ≤ ∑ i ∈ Finset.range (2 * M), dist (riemannFunc (u (i + 1))) (riemannFunc (u i)) ^ p :=
          heven_le
      _ ≤ V := hsum_bd
  have hcontra : V + 1 ≤ V := by
    have hL_bd := hL₀ L hL_ge0
    have h1 := (div_le_iff₀ hC_pos).mp hL_bd
    linarith
  linarith

end Papers.arxiv_2607_03450
