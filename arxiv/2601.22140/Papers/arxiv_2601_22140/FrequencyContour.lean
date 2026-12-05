module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.FrequencyIntegrability
public import Papers.arxiv_2601_22140.FrequencyResidues

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import PaperLib.NumberTheory.SelbergClass.HurwitzChebyshev
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-! # Lower Half-Plane Contour Limit, Digamma Expansion, and Small-$k$ Resummation

Evaluates the frequency integral (`freqIntegral_eq_paper_sub`, `freqIntegral_ne_paper`), Digamma
expansion (`digamma_sub_digamma_tsum`, `summable_digamma_sub_digamma_tsum`), and
`smallK_coth_resummation` (`summable_smallK_coth_resummation`,
`summable_smallK_coth_resummation_eq`) (lines 300–311, 1709–1776).
-/

namespace Papers.arxiv_2601_22140

open Complex Filter MeasureTheory Set
open scoped Real Topology

public section

private lemma coth_add_coth {u v : ℂ} (hu : Complex.sinh u ≠ 0) (hv : Complex.sinh v ≠ 0) :
    Complex.coth u + Complex.coth v =
      Complex.sinh (u + v) / (Complex.sinh u * Complex.sinh v) := by
  rw [Complex.coth_def, Complex.coth_def, Complex.sinh_add]; field_simp [hu, hv]; ring

private lemma vert_edge_tendsto_zero {a₁ a₂ : ℂ} {hb : ℝ} (hhb : 0 < hb)
    (ω R s : ℝ) (hR : 0 < R) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun L : ℝ ↦ ∫ y : ℝ in (-R)..0, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ)
      (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  let Cᵥ : ℝ := 16 * (hb / 2) * ‖Complex.sinh ((hb : ℂ) * (ω : ℂ) / 2)‖ * Real.exp (hb * |ω| / 2)
  have hbd_ev : ∀ᶠ L : ℝ in atTop,
      ‖∫ y : ℝ in (-R)..0, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ)
        (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (4 * R * Cᵥ) * (L ^ 2 * Real.exp (-hb * L)) := by
    let M₀ := max (max (|a₁.im| + 1) (|a₂.im| + |ω| + 1))
      (max (max (|ω| + 1) (|ω| + 2 / hb)) (|ω| + R))
    filter_upwards [eventually_ge_atTop M₀] with L hL
    simp only [M₀, max_le_iff] at hL; rcases hL with ⟨⟨hL1, hL2⟩, ⟨⟨_, hL3b⟩, hL4⟩⟩
    have hL_pos : 0 < L := by linarith [abs_nonneg a₁.im]
    have habs_sL : |s * L| = L := by rcases hs with rfl | rfl <;> simp [abs_of_pos hL_pos]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := 0)
      (f := fun y : ℝ ↦ freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ)
        (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      (C := 4 * Cᵥ * L ^ 2 * Real.exp (-hb * L)) fun y hy ↦ ?_
    · rw [sub_neg_eq_add, zero_add, abs_of_pos hR] at hnorm; exact hnorm.trans_eq (by ring)
    · rw [uIoc_of_le (by linarith)] at hy
      let z : ℂ := ((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I
      have hsub : L - |ω| ≤ |ω - s * L| := by
        simpa [habs_sL, abs_sub_comm] using abs_sub_abs_le_abs_sub (s * L) ω
      have hz0 : z ≠ 0 := fun h ↦ (mul_eq_zero.mp (by simpa [z] using congrArg Complex.re h :
        s * L = 0)).elim (fun hs0 ↦ by rcases hs with rfl | rfl <;> norm_num at hs0) hL_pos.ne'
      have hzw : (ω : ℂ) - z ≠ 0 := fun h ↦ by
        have h0 : ω - s * L = 0 := by simpa [z] using congrArg Complex.re h
        rw [h0, abs_zero] at hsub; linarith
      have hd1 : 1 ≤ ‖a₁ - Complex.I * z‖ := by
        have him : |a₁.im - s * L| ≤ ‖a₁ - Complex.I * z‖ :=
          (by simp [z] : (a₁ - Complex.I * z).im = a₁.im - s * L) ▸ abs_im_le_norm _
        have : L - |a₁.im| ≤ |a₁.im - s * L| := by
          simpa [habs_sL, abs_sub_comm] using abs_sub_abs_le_abs_sub (s * L) a₁.im
        linarith
      have hd2 : 1 ≤ ‖a₂ - Complex.I * (ω : ℂ) + Complex.I * z‖ := by
        have him : |a₂.im - ω + s * L| ≤ ‖a₂ - Complex.I * (ω : ℂ) + Complex.I * z‖ :=
          (by simp [z] : (a₂ - Complex.I * (ω : ℂ) + Complex.I * z).im = a₂.im - ω + s * L) ▸
            abs_im_le_norm _
        have htri := abs_sub_abs_le_abs_sub (s * L) (-(a₂.im - ω))
        rw [habs_sL, abs_neg, sub_neg_eq_add, add_comm (s * L)] at htri
        linarith [abs_sub a₂.im ω]
      have ha₁' : a₁ - Complex.I * z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hd1)
      have ha₂' : a₂ - Complex.I * ((ω : ℂ) - z) ≠ 0 := by
        rw [show a₂ - Complex.I * ((ω : ℂ) - z) = a₂ - Complex.I * (ω : ℂ) + Complex.I * z by ring]
        exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hd2)
      have h2_le : 2 ≤ L * hb := (div_le_iff₀ hhb).mp (by linarith [abs_nonneg ω])
      have hsub_ge2 : 2 ≤ (L - |ω|) * hb := (div_le_iff₀ hhb).mp (by linarith)
      have hz_re : |((hb : ℂ) * z / 2).re| = hb * L / 2 := by
        rw [show ((hb : ℂ) * z / 2).re = hb * (s * L) / 2 by simp [z],
          abs_div, abs_mul, abs_of_pos hhb, abs_of_pos (two_pos : (0 : ℝ) < 2), habs_sL]
      have hzw_re : |((hb : ℂ) * ((ω : ℂ) - z) / 2).re| = hb * |ω - s * L| / 2 := by
        rw [show ((hb : ℂ) * ((ω : ℂ) - z) / 2).re = hb * (ω - s * L) / 2 by simp [z],
          abs_div, abs_mul, abs_of_pos hhb, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have hnum1 : 1 ≤ |((hb : ℂ) * z / 2).re| := by rw [hz_re, le_div_iff₀ two_pos]; nlinarith
      have hnum2 : 1 ≤ |((hb : ℂ) * ((ω : ℂ) - z) / 2).re| := by
        rw [hzw_re, le_div_iff₀ two_pos]; nlinarith
      have hsh1 : Real.exp (hb * L / 2) / 4 ≤ ‖Complex.sinh ((hb : ℂ) * z / 2)‖ := by
        simpa only [hz_re] using norm_sinh_ge_of_re hnum1
      have hsh2 : Real.exp (hb * L / 2 - hb * |ω| / 2) / 4 ≤
          ‖Complex.sinh ((hb : ℂ) * ((ω : ℂ) - z) / 2)‖ := by
        have harg : hb * L / 2 - hb * |ω| / 2 ≤ |((hb : ℂ) * ((ω : ℂ) - z) / 2).re| := by
          rw [hzw_re]; nlinarith
        exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr harg) (by norm_num)).trans
          (norm_sinh_ge_of_re hnum2)
      have hs1 : Complex.sinh ((hb : ℂ) * z / 2) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hsh1)
      have hs2 : Complex.sinh ((hb : ℂ) * ((ω : ℂ) - z) / 2) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hsh2)
      rw [freqIntegrandD_eq_freqIntegrandCoth (Complex.ofReal_ne_zero.mpr hhb.ne') hz0 hzw ha₁' ha₂'
        hs1 hs2, freqIntegrandCoth_def]
      have hcoth : ‖Complex.coth ((hb : ℂ) * ((ω : ℂ) - z) / 2) + Complex.coth ((hb : ℂ) * z / 2)‖ ≤
          16 * ‖Complex.sinh ((hb : ℂ) * (ω : ℂ) / 2)‖ * Real.exp (hb * |ω| / 2) *
            Real.exp (-hb * L) := by
        rw [coth_add_coth hs2 hs1,
          show (hb : ℂ) * ((ω : ℂ) - z) / 2 + (hb : ℂ) * z / 2 = (hb : ℂ) * (ω : ℂ) / 2 by ring,
          norm_div, norm_mul, div_eq_mul_inv]
        have hden_sh : Real.exp (hb * L - hb * |ω| / 2) / 16 ≤
            ‖Complex.sinh ((hb : ℂ) * ((ω : ℂ) - z) / 2)‖ * ‖Complex.sinh ((hb : ℂ) * z / 2)‖ := by
          have hp := mul_le_mul hsh2 hsh1 (by positivity) (norm_nonneg _)
          rwa [div_mul_div_comm, ← Real.exp_add, show hb * L / 2 - hb * |ω| / 2 + hb * L / 2 =
            hb * L - hb * |ω| / 2 by ring, show (4 : ℝ) * 4 = 16 by norm_num] at hp
        have hinv : (‖Complex.sinh ((hb : ℂ) * ((ω : ℂ) - z) / 2)‖ *
            ‖Complex.sinh ((hb : ℂ) * z / 2)‖)⁻¹ ≤
            16 * Real.exp (hb * |ω| / 2) * Real.exp (-hb * L) :=
          (inv_anti₀ (by positivity : 0 < Real.exp (hb * L - hb * |ω| / 2) / 16) hden_sh).trans_eq
            <| by rw [inv_div, div_eq_mul_inv, ← Real.exp_neg,
              show -(hb * L - hb * |ω| / 2) = hb * |ω| / 2 + (-hb * L) by ring, Real.exp_add]; ring
        exact (mul_le_mul_of_nonneg_left hinv (norm_nonneg _)).trans_eq (by ring)
      have hy_abs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.trans hR.le⟩
      have hz_norm : ‖z‖ ≤ L + R := (norm_add_le _ _).trans <| by
        rw [Complex.norm_real, Real.norm_eq_abs, habs_sL, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]; linarith
      have hzw_norm : ‖(ω : ℂ) - z‖ ≤ |ω| + L + R :=
        (norm_sub_le (ω : ℂ) z).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
      have hrat : ‖((hb : ℂ) / 2) * (Complex.I * z * ((ω : ℂ) - z)) /
          ((a₁ - Complex.I * z) * (a₂ - Complex.I * (ω : ℂ) + Complex.I * z))‖ ≤
          (hb / 2) * (L + R) * (|ω| + L + R) := by
        rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_div,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhb, show ‖(2 : ℂ)‖ = 2 by norm_num,
          norm_mul]
        exact (div_le_div₀ (by positivity)
          (by gcongr : (hb / 2) * (‖z‖ * ‖(ω : ℂ) - z‖) ≤ (hb / 2) * ((L + R) * (|ω| + L + R)))
          (by positivity : (0 : ℝ) < 1 * 1)
          (mul_le_mul hd1 hd2 zero_le_one (norm_nonneg _))).trans_eq (by ring)
      have hLR : (L + R) * (|ω| + L + R) ≤ 4 * L ^ 2 := (mul_le_mul (show L + R ≤ 2 * L by
        linarith [abs_nonneg ω]) (show |ω| + L + R ≤ 2 * L by linarith) (by positivity)
        (by positivity)).trans_eq (by ring)
      rw [norm_mul]; exact (mul_le_mul hrat hcoth (norm_nonneg _) (by positivity)).trans <| by
        dsimp [Cᵥ]; calc _ = Cᵥ * ((L + R) * (|ω| + L + R)) * Real.exp (-hb * L) := by ring
          _ ≤ Cᵥ * (4 * L ^ 2) * Real.exp (-hb * L) := by gcongr
          _ = _ := by ring
  have ht : Tendsto (fun L : ℝ ↦ L ^ 2 * Real.exp (-hb * L)) atTop (𝓝 0) := by
    simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop hhb)).const_mul (hb ^ 2)⁻¹).congr fun L ↦ by
      dsimp [Function.comp_def]; field_simp [hhb.ne']
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) hbd_ev (by simpa using ht.const_mul (4 * R * Cᵥ)))

private lemma integral_sub_bottom_eq_residue {a₁ a₂ : ℂ} {hb ω : ℝ}
    (hhb : 0 < hb) (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (hω : ω ≠ 0)
    (hnc : ∀ k : ℕ+, (hb : ℂ) * a₁ ≠ 2 * Real.pi * (k : ℂ) ∧
      (hb : ℂ) * (a₁ - Complex.I * (ω : ℂ)) ≠ 2 * Real.pi * (k : ℂ))
    {N : ℕ} (hRN : 2 * (a₁.re + |a₁.im| + |a₂.im| + 1) ≤ 2 * Real.pi * ((N : ℝ) + 1 / 2) / hb) :
    let R : ℝ := 2 * Real.pi * ((N : ℝ) + 1 / 2) / hb
    Integrable (fun x : ℝ ↦
        freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) ((x : ℂ) - (R : ℂ) * Complex.I)) ∧
      (∫ x : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) (x : ℂ)) -
        (∫ x : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) ((x : ℂ) - (R : ℂ) * Complex.I)) =
          -(2 * Real.pi * Complex.I * rectResSum a₁ a₂ hb ω N) := by
  intro R
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith [abs_nonneg a₁.im, abs_nonneg a₂.im]) hRN
  obtain ⟨hcont, hbd⟩ := bottom_edge_cont_and_bound hhb ha₁ ha₂ ω hRN
  have hbot_int : Integrable (fun x : ℝ ↦
      freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) ((x : ℂ) - (R : ℂ) * Complex.I)) :=
    ((integrable_exp_neg_abs hhb).const_mul _).mono' hcont.aestronglyMeasurable (ae_of_all _ hbd)
  let L₀ : ℝ := max |ω| |a₁.im| + 1; let Ls : ℕ → ℝ := fun m ↦ L₀ + (m : ℝ)
  have hLs_top : Tendsto Ls atTop atTop :=
    tendsto_atTop_add_const_left atTop L₀ tendsto_natCast_atTop_atTop
  have hLs_bot : Tendsto (fun m ↦ -Ls m) atTop atBot := tendsto_neg_atTop_atBot.comp hLs_top
  have htop := intervalIntegral_tendsto_integral (integrable_freqIntegrandD hhb ha₁ ha₂ ω)
    hLs_bot hLs_top
  have hbot := intervalIntegral_tendsto_integral hbot_int hLs_bot hLs_top
  have hvert (s : ℝ) (hs : s = 1 ∨ s = -1) :=
    (vert_edge_tendsto_zero (a₁ := a₁) (a₂ := a₂) hhb ω R s hR_pos hs).comp hLs_top
  have hrect_lim : Tendsto (fun m : ℕ ↦ rectIntegral
      (fun z ↦ freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) z) (-Ls m) (Ls m) (-R) 0) atTop
      (𝓝 ((∫ x : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) ((x : ℂ) - (R : ℂ) * Complex.I)) -
        (∫ x : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) (x : ℂ)))) := by
    rw [show (fun m : ℕ ↦ rectIntegral (fun z ↦ freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) z)
        (-Ls m) (Ls m) (-R) 0) = fun m ↦
        (∫ x in (-Ls m)..(Ls m),
            freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) ((x : ℂ) - (R : ℂ) * Complex.I)) -
          (∫ x in (-Ls m)..(Ls m), freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) (x : ℂ)) +
          Complex.I * (∫ y in (-R)..0, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ)
            (((1 * Ls m : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-R)..0, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ)
            (((-1 * Ls m : ℝ) : ℂ) + (y : ℂ) * Complex.I)) by
      ext m; rw [rectIntegral_def]; simp only [Complex.ofReal_neg, Complex.ofReal_zero, zero_mul,
        add_zero, neg_mul, one_mul, ← sub_eq_add_neg]]
    simpa using ((hbot.sub htop).add ((hvert 1 (Or.inl rfl)).const_mul Complex.I)).sub
      ((hvert (-1) (Or.inr rfl)).const_mul Complex.I)
  have hlim := tendsto_nhds_unique hrect_lim (tendsto_const_nhds.congr fun m ↦
    (rect_residue_freqIntegrandD (L := Ls m) hhb ha₁ ha₂ hω hnc
      (lt_of_lt_of_le (by linarith [abs_nonneg a₁.im, abs_nonneg a₂.im]) hRN)
      (by dsimp only [Ls, L₀]; linarith [Nat.cast_nonneg (α := ℝ) m])).symm)
  exact ⟨hbot_int, by linear_combination -hlim⟩

private lemma interval_tanh_add_tanh_eq {hb : ℝ} (hhb : 0 < hb) (ω : ℝ) :
    ∫ x : ℝ, (hb / 2 : ℝ) * (Real.tanh (hb * (ω - x) / 2) + Real.tanh (hb * x / 2)) = hb * ω := by
  let F (x : ℝ) : ℝ := Real.log (Real.cosh (hb * x / 2)) - Real.log (Real.cosh (hb * (x - ω) / 2))
  have hderiv (x : ℝ) : HasDerivAt F
      ((hb / 2) * (Real.tanh (hb * (ω - x) / 2) + Real.tanh (hb * x / 2))) x := by
    have hd1 := (Real.hasDerivAt_log_cosh (hb * x / 2)).comp x
      (by simpa using ((hasDerivAt_id x).const_mul hb).div_const 2)
    have hd2 := (Real.hasDerivAt_log_cosh (hb * (x - ω) / 2)).comp x
      (by simpa using (((hasDerivAt_id x).sub_const ω).const_mul hb).div_const 2)
    have htn : Real.tanh (hb * (x - ω) / 2) = -Real.tanh (hb * (ω - x) / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        show hb * (x - ω) / 2 = -(hb * (ω - x) / 2) by ring, Real.sinh_neg, Real.cosh_neg, neg_div]
    exact (hd1.sub hd2).congr_deriv (by rw [htn]; ring)
  have hf_int : Integrable (fun x : ℝ ↦
      (hb / 2) * (Real.tanh (hb * (ω - x) / 2) + Real.tanh (hb * x / 2))) :=
    ((integrable_exp_neg_abs hhb).const_mul _).mono' (by fun_prop : Continuous fun x : ℝ ↦
      (hb / 2) * (Real.tanh (hb * (ω - x) / 2) + Real.tanh (hb * x / 2))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact tanh_add_tanh_bound hhb ω x)
  have hF_eq (x : ℝ) : F x = Real.log (Real.cosh (hb * x / 2) / Real.cosh (hb * (x - ω) / 2)) :=
    (Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne').symm
  have htop : Tendsto F atTop (𝓝 (hb * ω / 2)) := by
    have hc_top : Tendsto (fun x : ℝ ↦ Real.cosh (hb * x / 2) / Real.cosh (hb * (x - ω) / 2))
        atTop (𝓝 (Real.exp (hb * ω / 2))) := by
      refine ((((Real.tendsto_cosh_sub_div_cosh_add_atTop (hb * ω / 4)).inv₀
        (Real.exp_pos _).ne').comp (tendsto_atTop_add_const_right atTop (-(hb * ω / 4))
        ((tendsto_id.const_mul_atTop hhb).atTop_div_const two_pos))).congr'
        (Eventually.of_forall fun x ↦ by
          dsimp [Function.comp_def]; rw [inv_div]; congr 2 <;> ring)).trans ?_
      rw [← Real.exp_neg, show -(2 * (hb * ω / 4)) = -(hb * ω / 2) by ring, neg_neg]
    exact (((Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hc_top).congr
      fun x ↦ (hF_eq x).symm).trans (by rw [Real.log_exp])
  have hbot : Tendsto F atBot (𝓝 (-(hb * ω / 2))) := by
    have hc_bot : Tendsto (fun x : ℝ ↦ Real.cosh (hb * x / 2) / Real.cosh (hb * (x - ω) / 2))
        atBot (𝓝 (Real.exp (-(hb * ω / 2)))) := by
      refine (((Real.tendsto_cosh_sub_div_cosh_add_atTop (hb * ω / 4)).comp
        (tendsto_atTop_add_const_right atBot (hb * ω / 4) (tendsto_neg_atBot_atTop.comp
        ((tendsto_id.const_mul_atBot hhb).atBot_div_const two_pos)))).congr'
        (Eventually.of_forall fun x ↦ ?_)).trans (le_of_eq (congrArg
        (fun t ↦ 𝓝 (Real.exp t)) (by ring)))
      dsimp [Function.comp_def]
      rw [show -(hb * x / 2) + hb * ω / 4 - hb * ω / 4 = -(hb * x / 2) by ring,
        show -(hb * x / 2) + hb * ω / 4 + hb * ω / 4 = -(hb * (x - ω) / 2) by ring,
        Real.cosh_neg, Real.cosh_neg]
    exact (((Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hc_bot).congr
      fun x ↦ (hF_eq x).symm).trans (by rw [Real.log_exp])
  linarith [integral_of_hasDerivAt_of_tendsto hderiv hf_int hbot htop]

private lemma tendsto_bottom_integral {a₁ a₂ : ℂ} {hb : ℝ} (hhb : 0 < hb)
    (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (ω : ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ x : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ)
      ((x : ℂ) - ((2 * Real.pi * ((N : ℝ) + 1 / 2) / hb : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (-Complex.I * (hb : ℂ) * (ω : ℂ))) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (hb * (2 * (a₁.re + |a₁.im| + |a₂.im| + 1)) / (2 * Real.pi))
  have hRN_ge (n : ℕ) :
      2 * (a₁.re + |a₁.im| + |a₂.im| + 1) ≤ 2 * Real.pi * (((n + N₀ : ℕ) : ℝ) + 1 / 2) / hb := by
    have h2 := hN₀.trans_le (show (N₀ : ℝ) ≤ ((n + N₀ : ℕ) : ℝ) + 1 / 2 by push_cast; linarith)
    rw [div_lt_iff₀ Real.two_pi_pos] at h2; rw [le_div_iff₀ hhb]; linarith
  let g (x : ℝ) : ℂ := (((hb / 2 : ℝ) * (Real.tanh (hb * (ω - x) / 2) +
    Real.tanh (hb * x / 2)) : ℝ) : ℂ)
  let C₀ : ℝ := 12 * hb * |Real.sinh (hb * ω / 2)| * Real.exp (hb * |ω| / 2)
  have hlim : ∀ᵐ x : ℝ, Tendsto (fun n : ℕ ↦ freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ)
      ((x : ℂ) - ((2 * Real.pi * (((n + N₀ : ℕ) : ℝ) + 1 / 2) / hb : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 ((-Complex.I) * g x)) := ae_of_all _ fun x ↦ by
    simp_rw [fun n ↦ bottom_edge_eq a₁ a₂ hhb ω (n + N₀) x]
    have hR_top : Tendsto (fun n : ℕ ↦ 2 * Real.pi * (((n + N₀ : ℕ) : ℝ) + 1 / 2) / hb) atTop
        atTop := (((tendsto_atTop_add_const_right atTop ((N₀ : ℝ) + 1 / 2)
      tendsto_natCast_atTop_atTop).const_mul_atTop Real.two_pi_pos).atTop_div_const hhb).congr
      fun n ↦ by push_cast; ring
    have hinv : Tendsto (fun n : ℕ ↦
        ((2 * Real.pi * (((n + N₀ : ℕ) : ℝ) + 1 / 2) / hb : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ← Complex.ofReal_inv, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hR_top)
    have hrat : Tendsto (fun n : ℕ ↦
        let R : ℝ := 2 * Real.pi * (((n + N₀ : ℕ) : ℝ) + 1 / 2) / hb
        let z : ℂ := (x : ℂ) - (R : ℂ) * Complex.I
        Complex.I * z * ((ω : ℂ) - z) / ((a₁ - Complex.I * z) * (a₂ - Complex.I * ((ω : ℂ) - z))))
        atTop (𝓝 (-Complex.I)) := by
      have hq := ((((hinv.const_mul (x : ℂ)).sub_const Complex.I).const_mul Complex.I).mul
        ((hinv.const_mul ((ω - x : ℝ) : ℂ)).add_const Complex.I)).div
        (((hinv.const_mul (a₁ - Complex.I * (x : ℂ))).sub_const 1).mul
          ((hinv.const_mul (a₂ - Complex.I * ((ω - x : ℝ) : ℂ))).add_const 1)) (by simp)
      refine (hq.mono_right (le_of_eq (congrArg 𝓝 (by
        simp only [mul_zero, zero_sub, zero_add]; rw [mul_neg, Complex.I_mul_I]; ring)))).congr' ?_
      filter_upwards [hR_top.eventually_gt_atTop 0] with n hRpos
      simp only [Pi.div_apply]
      set R : ℂ := ((2 * Real.pi * (((n + N₀ : ℕ) : ℝ) + 1 / 2) / hb : ℝ) : ℂ)
      have hRc : R ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
      rw [Complex.ofReal_sub,
        show (x : ℂ) * R⁻¹ - Complex.I = ((x : ℂ) - R * Complex.I) * R⁻¹ by field_simp [hRc],
        show ((ω : ℂ) - (x : ℂ)) * R⁻¹ + Complex.I =
            ((ω : ℂ) - ((x : ℂ) - R * Complex.I)) * R⁻¹ by field_simp [hRc]; ring,
        show (a₁ - Complex.I * (x : ℂ)) * R⁻¹ - 1 =
            (a₁ - Complex.I * ((x : ℂ) - R * Complex.I)) * R⁻¹ by
          field_simp [hRc]; linear_combination -R * Complex.I_mul_I,
        show (a₂ - Complex.I * ((ω : ℂ) - (x : ℂ))) * R⁻¹ + 1 =
            (a₂ - Complex.I * ((ω : ℂ) - ((x : ℂ) - R * Complex.I))) * R⁻¹ by
          field_simp [hRc]; linear_combination R * Complex.I_mul_I,
        show ∀ A B C D : ℂ, Complex.I * (A * R⁻¹) * (B * R⁻¹) / ((C * R⁻¹) * (D * R⁻¹)) =
            (Complex.I * A * B) * (R⁻¹ * R⁻¹) / ((C * D) * (R⁻¹ * R⁻¹)) by intros; ring,
        mul_div_mul_right _ _ (mul_ne_zero (inv_ne_zero hRc) (inv_ne_zero hRc))]
    simpa [g] using hrat.mul tendsto_const_nhds
  have hint_g : ∫ x : ℝ, (-Complex.I) * g x = -Complex.I * (hb : ℂ) * (ω : ℂ) := by
    rw [integral_const_mul, show ∫ x : ℝ, g x = ((hb * ω : ℝ) : ℂ) from (integral_ofReal (𝕜 := ℂ)
      (f := fun x : ℝ ↦ (hb / 2) * (Real.tanh (hb * (ω - x) / 2) + Real.tanh (hb * x / 2)))).trans
      (congrArg ((↑) : ℝ → ℂ) (interval_tanh_add_tanh_eq hhb ω))]; push_cast; ring
  have hdct := tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ C₀ * Real.exp (-hb * |x|))
    (fun n ↦ (bottom_edge_cont_and_bound hhb ha₁ ha₂ ω (hRN_ge n)).1.aestronglyMeasurable)
    ((integrable_exp_neg_abs hhb).const_mul C₀)
    (fun n ↦ ae_of_all _ (bottom_edge_cont_and_bound hhb ha₁ ha₂ ω (hRN_ge n)).2) hlim
  rw [hint_g] at hdct; exact (tendsto_add_atTop_iff_nat N₀).mp hdct

private lemma hasSum_inv_sub_inv_eq_digamma {u v : ℂ}
    (hu : ∀ m : ℕ, u + m ≠ 0) (hv : ∀ m : ℕ, v + m ≠ 0) :
    HasSum (fun l : ℕ ↦ 1 / (((l + 1 : ℕ) : ℂ) + v) - 1 / (((l + 1 : ℕ) : ℂ) + u))
      (Complex.digamma u - Complex.digamma v - (1 / v - 1 / u)) := by
  rw [← show (∑' l : ℕ, u / (((l + 1 : ℕ) : ℂ) * (((l + 1 : ℕ) : ℂ) + u))) -
        (∑' l : ℕ, v / (((l + 1 : ℕ) : ℂ) * (((l + 1 : ℕ) : ℂ) + v))) =
      Complex.digamma u - Complex.digamma v - (1 / v - 1 / u) by
    rw [SelbergClass.digamma_eq_euler_series hu, SelbergClass.digamma_eq_euler_series hv]; ring]
  exact ((SelbergClass.summable_digamma_euler_series u).hasSum.sub
    (SelbergClass.summable_digamma_euler_series v).hasSum).congr_fun fun l ↦ by
    have hu' : (l : ℂ) + 1 + u ≠ 0 := by simpa [add_comm] using hu (l + 1)
    have hv' : (l : ℂ) + 1 + v ≠ 0 := by simpa [add_comm] using hv (l + 1)
    push_cast; field_simp [show (l : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero l, hu', hv']
    ring

private lemma digamma_neg_eq {u : ℂ} (hu : ∀ n : ℤ, u ≠ n) :
    Complex.digamma (-u) = Complex.digamma u + Real.pi * Complex.cot (Real.pi * u) + 1 / u := by
  have h1 := Complex.digamma_apply_add_one (-u) fun m h ↦ hu m (by linear_combination -h)
  rw [show -u + 1 = 1 - u by ring] at h1
  linear_combination Complex.digamma_one_sub hu - h1 + (by simp [one_div] : 1 / u = -(-u)⁻¹)

private lemma tendsto_neg_I_rectResSum {a₁ a₂ : ℂ} {hb : ℝ} (hhb : 0 < hb)
    (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (ω : ℝ)
    (hnc : ∀ k : ℕ+, (hb : ℂ) * a₁ ≠ 2 * Real.pi * (k : ℂ) ∧
      (hb : ℂ) * (a₁ - Complex.I * (ω : ℂ)) ≠ 2 * Real.pi * (k : ℂ)) :
    Tendsto (fun N : ℕ ↦ -Complex.I * rectResSum a₁ a₂ hb ω N) atTop
      (𝓝 (freqIntegralPaper a₁ a₂ (hb : ℂ) (ω : ℂ))) := by
  let C : ℂ := ((2 * Real.pi / hb : ℝ) : ℂ); let S : ℂ := a₁ + a₂ - Complex.I * (ω : ℂ)
  have hre_ne {u : ℂ} (hu : 0 < u.re) : u ≠ 0 := fun h ↦ hu.ne' (by simp [h])
  have hC : C ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hC_inv : 1 / C = (hb : ℂ) / (2 * Real.pi) := by dsimp [C]; push_cast; field_simp [hhb.ne']
  have hS : S ≠ 0 := hre_ne (by simpa [S] using add_pos ha₁ ha₂)
  have ha2_ne : a₂ ≠ 0 := hre_ne ha₂
  have ha2w_ne : a₂ - Complex.I * (ω : ℂ) ≠ 0 := hre_ne (by simpa using ha₂)
  let zA := a₁ / C; let zA' := (a₁ - Complex.I * (ω : ℂ)) / C
  let zB := a₂ / C; let zB' := (a₂ - Complex.I * (ω : ℂ)) / C
  have hre_div (u : ℂ) : (u / C).re = u.re * (hb / (2 * Real.pi)) := by
    rw [show u / C = u * (((hb / (2 * Real.pi) : ℝ) : ℂ)) by
      dsimp [C]; push_cast; field_simp [hhb.ne'], Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hre_pos (u : ℂ) (hu : 0 < u.re) (m : ℕ) : u / C + (m : ℂ) ≠ 0 :=
    hre_ne <| by rw [Complex.add_re, hre_div u, Complex.natCast_re]; positivity
  have hz_int {u : ℂ} (hu : 0 < u.re) (hnu : ∀ k : ℕ+, (hb : ℂ) * u ≠ 2 * Real.pi * (k : ℂ)) :
      ∀ n : ℤ, u / C ≠ n := fun n h ↦ by
    rcases le_or_gt n 0 with hn | hn
    · have hre := congrArg Complex.re h; rw [hre_div u, Complex.intCast_re] at hre
      have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      linarith [show 0 < u.re * (hb / (2 * Real.pi)) by positivity]
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
      apply hnu ⟨k + 1, Nat.succ_pos k⟩; rw [hk] at h; dsimp [C] at h
      simp only [PNat.mk_coe]; push_cast at h ⊢; field_simp [hhb.ne'] at h ⊢; linear_combination h
  have hzA_int := hz_int ha₁ (fun k ↦ (hnc k).1)
  have hzA'_int := hz_int (by simpa using ha₁) (fun k ↦ (hnc k).2)
  have hsumB := hasSum_inv_sub_inv_eq_digamma (u := zB) (v := zB')
    (hre_pos _ ha₂) (hre_pos _ (by simpa using ha₂))
  have hsumA := hasSum_inv_sub_inv_eq_digamma (u := -zA) (v := -zA')
    (fun m h ↦ hzA_int m (by dsimp only [zA] at h; linear_combination -h))
    (fun m h ↦ hzA'_int m (by dsimp only [zA'] at h; linear_combination -h))
  have hterm (n : ℕ) : -Complex.I * (res1 a₁ a₂ hb ω n + res2 a₁ a₂ hb ω n) =
      (1 / C) * (a₂ * (a₂ - Complex.I * (ω : ℂ)) / S) *
        (1 / (((n + 1 : ℕ) : ℂ) + zB') - 1 / (((n + 1 : ℕ) : ℂ) + zB)) +
      (1 / C) * (a₁ * (a₁ - Complex.I * (ω : ℂ)) / S) *
        (1 / (((n + 1 : ℕ) : ℂ) + (-zA')) - 1 / (((n + 1 : ℕ) : ℂ) + (-zA))) := by
    let wR : ℝ := ((n + 1 : ℕ) : ℝ) * (2 * Real.pi / hb); let w : ℂ := (wR : ℂ)
    have hwR : 0 < wR := by positivity
    have hd1 : a₁ - w ≠ 0 := fun h ↦ hzA_int ((n + 1 : ℕ) : ℤ) <| by
      dsimp [zA, w, wR, C] at *; push_cast at h ⊢; field_simp [hhb.ne'] at h ⊢; linear_combination h
    have hd2 : a₂ - Complex.I * (ω : ℂ) + w ≠ 0 := hre_ne (by simpa [w] using add_pos ha₂ hwR)
    have hd3 : a₂ + w ≠ 0 := hre_ne (by simpa [w] using add_pos ha₂ hwR)
    have hd4 : a₁ - Complex.I * (ω : ℂ) - w ≠ 0 := fun h ↦ hzA'_int ((n + 1 : ℕ) : ℤ) <| by
      dsimp [zA', w, wR, C] at *; push_cast at h ⊢
      field_simp [hhb.ne'] at h ⊢; linear_combination h
    have hwC : w = ((n + 1 : ℕ) : ℂ) * C := by dsimp [w, wR, C]; push_cast; ring
    have hB_aux (u : ℂ) : 1 / C * (1 / (((n + 1 : ℕ) : ℂ) + u / C)) = 1 / (u + w) := by
      rw [show ((n + 1 : ℕ) : ℂ) + u / C = (u + w) / C by rw [hwC]; field_simp [hC]; ring]
      simp only [one_div]; rw [inv_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
    have hA_aux (u : ℂ) : 1 / C * (1 / (((n + 1 : ℕ) : ℂ) + (-u / C))) = -(1 / (u - w)) := by
      rw [show ((n + 1 : ℕ) : ℂ) + (-u / C) = -((u - w) / C) by rw [hwC]; field_simp [hC]; ring]
      simp only [one_div]
      rw [inv_neg, inv_div, mul_neg, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
    rw [res1_def, res2_def,
      show matFreq hb n = w by rw [matFreq_def]; dsimp [w, wR]; push_cast; ring,
      show w * (w - Complex.I * (ω : ℂ)) / ((a₁ - w) * (a₂ - Complex.I * (ω : ℂ) + w)) =
        (a₁ * (a₁ - Complex.I * (ω : ℂ)) / (a₁ - w) +
          a₂ * (a₂ - Complex.I * (ω : ℂ)) / (a₂ - Complex.I * (ω : ℂ) + w)) / S - 1 by
        field_simp [hd1, hd2, hS]; ring,
      show w * (Complex.I * (ω : ℂ) + w) / ((a₂ + w) * (a₁ - Complex.I * (ω : ℂ) - w)) =
        (a₂ * (a₂ - Complex.I * (ω : ℂ)) / (a₂ + w) +
          a₁ * (a₁ - Complex.I * (ω : ℂ)) / (a₁ - Complex.I * (ω : ℂ) - w)) / S - 1 by
        field_simp [hd3, hd4, hS]; ring,
      mul_assoc (1 / C), mul_left_comm (1 / C), mul_sub (1 / C), hB_aux _, hB_aux _,
      mul_assoc (1 / C), mul_left_comm (1 / C), mul_sub (1 / C), show -zA' = -(a₁ - Complex.I *
      (ω : ℂ)) / C by dsimp [zA']; ring, show -zA = -a₁ / C by dsimp [zA]; ring, hA_aux _, hA_aux _]
    ring_nf; simp only [Complex.I_sq, Complex.I_pow_three]; ring
  refine (((hsumB.tendsto_sum_nat.const_mul ((1 / C) * (a₂ * (a₂ - Complex.I * (ω : ℂ)) / S))).add
    (hsumA.tendsto_sum_nat.const_mul ((1 / C) * (a₁ * (a₁ - Complex.I * (ω : ℂ)) / S)))).const_add
    (-Complex.I * res0 a₁ a₂ hb ω)).congr' (Eventually.of_forall fun N ↦ ?_) |>.trans
    (le_of_eq (congrArg 𝓝 ?_))
  · rw [rectResSum_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      show -Complex.I * (res0 a₁ a₂ hb ω + ∑ n ∈ Finset.range N, res1 a₁ a₂ hb ω n +
          ∑ n ∈ Finset.range N, res2 a₁ a₂ hb ω n) = -Complex.I * res0 a₁ a₂ hb ω +
          ∑ n ∈ Finset.range N, -Complex.I * (res1 a₁ a₂ hb ω n + res2 a₁ a₂ hb ω n) by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]; ring]
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ (hterm n).symm
  · have hpi (u : ℂ) : Real.pi * (u / C) = (hb : ℂ) / 2 * u := by
      dsimp [C]; push_cast; field_simp [hhb.ne']
    have hmul_C (u : ℂ) : u / C = (hb : ℂ) / (2 * Real.pi) * u := by
      dsimp [C]; push_cast; field_simp [hhb.ne']
    have h1B : 1 / zB' - 1 / zB =
        C * (Complex.I * (ω : ℂ) / (a₂ * (a₂ - Complex.I * (ω : ℂ)))) := by
      dsimp [zB, zB']; field_simp [hC, ha2_ne, ha2w_ne]; ring
    have hdigA : Complex.digamma (-zA) - Complex.digamma (-zA') - (1 / (-zA') - 1 / (-zA)) =
        (Complex.digamma zA - Complex.digamma zA') +
          Real.pi * (Complex.cot (Real.pi * zA) - Complex.cot (Real.pi * zA')) := by
      rw [show Complex.digamma (-zA) = Complex.digamma zA + Real.pi * Complex.cot (Real.pi * zA) +
          1 / zA from digamma_neg_eq hzA_int,
        show Complex.digamma (-zA') = Complex.digamma zA' + Real.pi * Complex.cot (Real.pi * zA') +
          1 / zA' from digamma_neg_eq hzA'_int,
        one_div (-zA'), one_div (-zA), inv_neg, inv_neg]; ring
    have hcot : (1 / C) * (a₁ * (a₁ - Complex.I * (ω : ℂ)) / S) * (Real.pi * (Complex.cot
        ((hb : ℂ) / 2 * a₁) - Complex.cot ((hb : ℂ) / 2 * (a₁ - Complex.I * (ω : ℂ))))) =
        -(-Complex.I * res0 a₁ a₂ hb ω) := by
      rw [show -Complex.I * res0 a₁ a₂ hb ω = (hb : ℂ) / 2 * (a₁ * (a₁ - Complex.I * (ω : ℂ)) / S) *
          (Complex.cot ((hb : ℂ) / 2 * (a₁ - Complex.I * (ω : ℂ))) -
            Complex.cot ((hb : ℂ) / 2 * a₁)) by
          rw [res0_def]; dsimp only [S]; ring_nf
          simp only [Complex.I_sq, Complex.I_pow_three]; ring, hC_inv]
      field_simp [Real.pi_ne_zero, hS]; ring
    have hrem : (1 / C) * (a₂ * (a₂ - Complex.I * (ω : ℂ)) / S) *
        (C * (Complex.I * (ω : ℂ) / (a₂ * (a₂ - Complex.I * (ω : ℂ))))) =
        Complex.I * (ω : ℂ) / S := by field_simp [hC, hS, ha2_ne, ha2w_ne]
    rw [hdigA, h1B, mul_add, show Real.pi * zA = _ from hpi a₁, show Real.pi * zA' = _ from
      hpi (a₁ - Complex.I * (ω : ℂ)), mul_sub, hcot, hrem, hC_inv]
    dsimp only [zA, zA', zB, zB']; rw [hmul_C a₁, hmul_C (a₁ - Complex.I * (ω : ℂ)), hmul_C a₂,
      hmul_C (a₂ - Complex.I * (ω : ℂ)), freqIntegralPaper_def]; dsimp only [S]; ring

private lemma freqIntegral_eq_paper_sub_of_hnc {a₁ a₂ : ℂ} {hb : ℝ} (hhb : 0 < hb)
    (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) {ω : ℝ} (hω : ω ≠ 0)
    (hnc : ∀ k : ℕ+, (hb : ℂ) * a₁ ≠ 2 * Real.pi * (k : ℂ) ∧
      (hb : ℂ) * (a₁ - Complex.I * (ω : ℂ)) ≠ 2 * Real.pi * (k : ℂ)) :
    (∫ ω' : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ)) / (2 * Real.pi) =
      freqIntegralPaper a₁ a₂ (hb : ℂ) (ω : ℂ) -
        Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (hb * (2 * (a₁.re + |a₁.im| + |a₂.im| + 1)) / (2 * Real.pi))
  have hconst_ev : ∀ᶠ N : ℕ in atTop,
      (∫ ω' : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ)) / (2 * Real.pi) =
        -Complex.I * rectResSum a₁ a₂ hb ω N + (∫ x : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ)
          ((x : ℂ) - ((2 * Real.pi * ((N : ℝ) + 1 / 2) / hb : ℝ) : ℂ) * Complex.I)) /
          (2 * Real.pi) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hRN : 2 * (a₁.re + |a₁.im| + |a₂.im| + 1) ≤ 2 * Real.pi * ((N : ℝ) + 1 / 2) / hb := by
      have h2 := hN₀.trans_le
        (show (N₀ : ℝ) ≤ (N : ℝ) + 1 / 2 by linarith [Nat.cast_le (α := ℝ).mpr hN])
      rw [div_lt_iff₀ Real.two_pi_pos] at h2; rw [le_div_iff₀ hhb]; linarith
    rw [show ∫ x : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) (x : ℂ) =
        (∫ x : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ)
          ((x : ℂ) - ((2 * Real.pi * ((N : ℝ) + 1 / 2) / hb : ℝ) : ℂ) * Complex.I)) -
          2 * Real.pi * Complex.I * rectResSum a₁ a₂ hb ω N by
        linear_combination (integral_sub_bottom_eq_residue hhb ha₁ ha₂ hω hnc hRN).2]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
  linear_combination tendsto_nhds_unique (tendsto_const_nhds.congr' hconst_ev)
    ((tendsto_neg_I_rectResSum hhb ha₁ ha₂ ω hnc).add
      ((tendsto_bottom_integral hhb ha₁ ha₂ ω).div_const (2 * (Real.pi : ℂ))))

private lemma avoidIntSeq (a₁ : ℂ) {hb : ℝ} (hhb : 0 < hb) (ha₁ : 0 < a₁.re) (ω : ℝ) :
    ∃ δ : ℕ → ℝ, (∀ m : ℕ, 0 < δ m ∧ δ m ≤ 1 / ((m : ℝ) + 1)) ∧
      ∀ m : ℕ, ∀ k : ℕ+, (hb : ℂ) * (a₁ + (δ m : ℂ)) ≠ 2 * Real.pi * (k : ℂ) ∧
        (hb : ℂ) * (a₁ + (δ m : ℂ) - Complex.I * (ω : ℂ)) ≠ 2 * Real.pi * (k : ℂ) := by
  let K : ℕ := ⌈hb * (a₁.re + 1) / (2 * Real.pi)⌉₊ + 1
  let bad : Finset ℝ := (Finset.Icc 1 K).image fun k : ℕ ↦ 2 * Real.pi * (k : ℝ) / hb - a₁.re
  have hchoose (m : ℕ) : ∃ d : ℝ, (0 < d ∧ d ≤ 1 / ((m : ℝ) + 1)) ∧ d ∉ bad := by
    let f : ℕ → ℝ := fun j ↦ (1 / ((m : ℝ) + 1)) * (((j : ℝ) + 1) / ((K : ℝ) + 2))
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ Nat.cast_injective (R := ℝ) <| by
      dsimp only [f] at h; field_simp at h; exact add_right_cancel h
    have hcard : bad.card < ((Finset.range (K + 1)).image f).card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]; dsimp only [bad]
      exact (Finset.card_image_le.trans (by simp)).trans_lt (Nat.lt_succ_self K)
    obtain ⟨d, hdc, hdb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    rcases Finset.mem_image.mp hdc with ⟨j, hj, rfl⟩
    have hj_lt : (j : ℝ) < K + 1 := by exact_mod_cast Finset.mem_range.mp hj
    exact ⟨f j, ⟨by positivity, mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))⟩, hdb⟩
  choose δ hδ1 hδ2 using hchoose; refine ⟨δ, hδ1, fun m k ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩ <;>
  · have hre := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero, Complex.add_re, Complex.sub_re, Complex.I_re, Complex.I_im, mul_zero,
      Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] at hre
    have hdm : δ m ≤ 1 := (hδ1 m).2.trans
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))
    have h1 : ((k : ℕ) : ℝ) ≤ hb * (a₁.re + 1) / (2 * Real.pi) := by
      rw [le_div_iff₀ Real.two_pi_pos]; nlinarith [Real.two_pi_pos]
    exact hδ2 m <| Finset.mem_image.mpr ⟨(k : ℕ), Finset.mem_Icc.mpr ⟨k.pos,
      (Nat.cast_le.mp (h1.trans (Nat.le_ceil _))).trans (Nat.le_succ _)⟩,
      by field_simp [hhb.ne']; linarith⟩

private lemma continuousAt_digamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt Complex.digamma z :=
  (Complex.analyticAt_polygamma 0 fun k h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]).continuousAt.congr
    (Eventually.of_forall fun _ ↦ Complex.polygamma_zero _)

/-- Evaluates the one-loop frequency integral by lower half-plane contour (`eq (1709–1761)`). -/
theorem freqIntegral_eq_paper_sub {a₁ a₂ : ℂ} {hb : ℝ} (hhb : 0 < hb)
    (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (ω : ℝ) :
    (∫ ω' : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ)) / (2 * Real.pi) =
      freqIntegralPaper a₁ a₂ (hb : ℂ) (ω : ℂ) -
        Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi) := by
  by_cases hω : ω = 0
  · subst hω
    have hsum : a₁ + a₂ ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.zero_re] at hre
      linarith
    have hre_pos {u : ℂ} (hu : 0 < u.re) (k : ℕ) :
        (hb : ℂ) / (2 * Real.pi) * u + (k : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h
      rw [Complex.add_re, Complex.natCast_re, Complex.zero_re,
        show (hb : ℂ) / (2 * Real.pi) * u = ((hb / (2 * Real.pi) : ℝ) : ℂ) * u by
          push_cast; rfl,
        Complex.re_ofReal_mul] at hre
      linarith [mul_pos (div_pos hhb Real.two_pi_pos) hu, Nat.cast_nonneg (α := ℝ) k]
    have hint0 (ω' : ℝ) : freqIntegrandD a₁ a₂ (hb : ℂ) 0 (ω' : ℂ) = 0 := by
      obtain ⟨hd1, hd2⟩ := denom_re_pos ha₁ ha₂ 0 ω'
      have ha₂' : a₂ + Complex.I * (ω' : ℂ) ≠ 0 := by
        simpa [sub_zero] using hd2
      refine freqIntegrandD_zero a₁ a₂ (hb : ℂ) (ω' : ℂ) hd1 ha₂' fun hne ↦ ?_
      have hnz : hb * ω' / 2 ≠ 0 := fun h0 ↦ hne <| by
        have h1 : hb * ω' = 0 := by linarith
        exact_mod_cast h1
      rw [show (hb : ℂ) * (ω' : ℂ) / 2 = ((hb * ω' / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_sinh, Complex.ofReal_ne_zero]
      exact Real.sinh_ne_zero.mpr hnz
    simp [hint0, freqIntegralPaper_zero a₁ a₂ (hb : ℂ) hsum (hre_pos ha₁) (hre_pos ha₂)]
  obtain ⟨δ, hδ_bd, hδ_nc⟩ := avoidIntSeq a₁ hhb ha₁ ω
  have hre_le (m : ℕ) : a₁.re ≤ (a₁ + (δ m : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith [(hδ_bd m).1]
  have hδ_pos (m : ℕ) : 0 < (a₁ + (δ m : ℂ)).re := ha₁.trans_le (hre_le m)
  have ha₁_lim : Tendsto (fun m : ℕ ↦ a₁ + (δ m : ℂ)) atTop (𝓝 a₁) := by
    simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp (squeeze_zero
      (fun m ↦ (hδ_bd m).1.le) (fun m ↦ (hδ_bd m).2) tendsto_one_div_add_atTop_nhds_zero_nat))
  obtain ⟨K, _, hK⟩ := norm_freqIntegrandD_le hhb ha₁ ha₂ ω
  have hlhs_int : Tendsto (fun m : ℕ ↦
      ∫ ω' : ℝ, freqIntegrandD (a₁ + (δ m : ℂ)) a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ))
      atTop (𝓝 (∫ ω' : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence (fun ω' : ℝ ↦ K * Real.exp (-(hb / 2) * |ω'|))
      (fun m ↦ (continuous_freqIntegrandD (hδ_pos m) ha₂ ω).aestronglyMeasurable)
      ((integrable_exp_neg_abs (half_pos hhb)).const_mul K)
      (fun m ↦ ae_of_all _ fun ω' ↦ hK (hre_le m) le_rfl ω') (ae_of_all _ fun ω' ↦ ?_)
    obtain ⟨hd1, hd2⟩ := denom_re_pos ha₁ ha₂ ω ω'
    exact (ContinuousAt.div continuousAt_const (by fun_prop) (mul_ne_zero hd1 (by
      rwa [show a₂ - Complex.I * ((ω : ℂ) - (ω' : ℂ)) = a₂ - Complex.I * (ω : ℂ) + Complex.I *
        (ω' : ℂ) by ring])) : ContinuousAt (fun z : ℂ ↦ freqIntegrandD z a₂ (hb : ℂ) (ω : ℂ)
      (ω' : ℂ)) a₁).tendsto.comp ha₁_lim
  have hrhs_lim : Tendsto (fun m : ℕ ↦ freqIntegralPaper (a₁ + (δ m : ℂ)) a₂ (hb : ℂ) (ω : ℂ))
      atTop (𝓝 (freqIntegralPaper a₁ a₂ (hb : ℂ) (ω : ℂ))) := by
    refine ContinuousAt.tendsto (?_ : ContinuousAt
      (fun z : ℂ ↦ freqIntegralPaper z a₂ (hb : ℂ) (ω : ℂ)) a₁) |>.comp ha₁_lim
    simp only [freqIntegralPaper_def]
    have hS_ne : a₁ + a₂ - Complex.I * (ω : ℂ) ≠ 0 :=
      fun h ↦ by linarith [(by simpa using congrArg Complex.re h : a₁.re + a₂.re = 0)]
    have hre (z : ℂ) : ((hb : ℂ) / (2 * Real.pi) * z).re = (hb / (2 * Real.pi)) * z.re := by
      rw [show (hb : ℂ) / (2 * Real.pi) * z = (((hb / (2 * Real.pi) : ℝ) : ℂ)) * z by
        push_cast; rfl, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hd1 := (continuousAt_digamma_of_re_pos (by rw [hre]; positivity)).comp
      (by fun_prop : ContinuousAt (fun z : ℂ ↦ (hb : ℂ) / (2 * Real.pi) * z) a₁)
    have hd2 := (continuousAt_digamma_of_re_pos (by
      rw [hre, show (a₁ - Complex.I * (ω : ℂ)).re = a₁.re by simp]; positivity)).comp
      (by fun_prop : ContinuousAt
        (fun z : ℂ ↦ (hb : ℂ) / (2 * Real.pi) * (z - Complex.I * (ω : ℂ))) a₁)
    have hcs : ContinuousAt (fun z : ℂ ↦ z + a₂ - Complex.I * (ω : ℂ)) a₁ := by fun_prop
    exact ((((by fun_prop : ContinuousAt (fun z : ℂ ↦ z * (z - Complex.I * (ω : ℂ))) a₁).div
      hcs hS_ne).mul (hd1.sub hd2)).add
      ((continuousAt_const.div hcs hS_ne).mul continuousAt_const)).const_mul _ |>.sub
      (continuousAt_const.div hcs hS_ne)
  exact tendsto_nhds_unique (hlhs_int.div_const (2 * (Real.pi : ℂ))) ((hrhs_lim.sub_const _).congr
    fun m ↦ (freqIntegral_eq_paper_sub_of_hnc hhb (hδ_pos m) ha₂ hω (hδ_nc m)).symm)

/-- Shows `freqIntegralPaper` misses the `-i∞` arc contribution for `ω ≠ 0` (`eq (1749–1761)`). -/
theorem freqIntegral_ne_paper {a₁ a₂ : ℂ} {hb : ℝ} (hhb : 0 < hb)
    (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) {ω : ℝ} (hω : ω ≠ 0) :
    (∫ ω' : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ)) / (2 * Real.pi) ≠
      freqIntegralPaper a₁ a₂ (hb : ℂ) (ω : ℂ) := by
  rw [freqIntegral_eq_paper_sub hhb ha₁ ha₂ ω]
  exact mt sub_eq_self.mp <| div_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hhb.ne')) (Complex.ofReal_ne_zero.mpr hω))
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

/-! ### Digamma Taylor expansion (`eq (1772–1776)`) and small-$k$ resummation (`eq (300–311)`) -/

private lemma hurwitzZetaNat_one_eq_riemannZeta (n : ℕ) :
    SelbergClass.hurwitzZetaNat (n + 2) 1 = riemannZeta (n + 2) := by
  rw [SelbergClass.hurwitzZetaNat_def, show (n + 2 : ℂ) = ((n + 2 : ℕ) : ℂ) by push_cast; rfl,
    zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])]
  exact tsum_congr fun m ↦ by rw [Complex.cpow_natCast, add_comm (m : ℂ) 1]

/-- The Digamma difference Taylor series is `Summable` on the open unit disk (`eq (1772–1776)`). -/
theorem summable_digamma_sub_digamma_tsum {z₁ z₂ : ℂ} (hz₁_lt : ‖z₁‖ < 1)
    (hz₂_lt : ‖z₂‖ < 1) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ (n + 2) * riemannZeta (n + 2) * (z₁ ^ (n + 1) - z₂ ^ (n + 1)) := by
  have hs1 := SelbergClass.summable_pow_mul_hurwitzZetaNat (z := 1) (w := -z₁)
    (by norm_num) (by simpa using hz₁_lt)
  have hs2 := SelbergClass.summable_pow_mul_hurwitzZetaNat (z := 1) (w := -z₂)
    (by norm_num) (by simpa using hz₂_lt)
  refine ((Summable.neg hs1).sub (Summable.neg hs2)).congr fun n ↦ ?_
  rw [hurwitzZetaNat_one_eq_riemannZeta n, show -z₁ = (-1 : ℂ) * z₁ by ring,
    show -z₂ = (-1 : ℂ) * z₂ by ring, mul_pow, mul_pow,
    show (-1 : ℂ) ^ (n + 2) = -((-1 : ℂ) ^ (n + 1)) by rw [pow_succ]; ring]
  ring

/-- Proves the Digamma difference Taylor series on the open unit disk (`eq (1772–1776)`). -/
theorem digamma_sub_digamma_tsum {z₁ z₂ : ℂ} (hz₁_lt : ‖z₁‖ < 1) (hz₂_lt : ‖z₂‖ < 1)
    (hz₁_ne : z₁ ≠ 0) (hz₂_ne : z₂ ≠ 0) :
    Complex.digamma z₁ - Complex.digamma z₂ =
      (z₁ - z₂) / (z₁ * z₂) +
        ∑' n : ℕ, (-1 : ℂ) ^ (n + 2) * riemannZeta (n + 2) * (z₁ ^ (n + 1) - z₂ ^ (n + 1)) := by
  have hnonneg {z : ℂ} (hz_lt : ‖z‖ < 1) (hz_ne : z ≠ 0) (m : ℕ) : z ≠ -(m : ℂ) := by
    rcases m with _ | m; · simpa using hz_ne
    · intro h; have hn := congrArg norm h; rw [norm_neg, Complex.norm_natCast] at hn
      linarith [show (1 : ℝ) ≤ (m + 1 : ℕ) from by exact_mod_cast Nat.succ_pos m]
  have hs1 := SelbergClass.summable_pow_mul_hurwitzZetaNat (z := 1) (w := -z₁)
    (by norm_num) (by simpa using hz₁_lt)
  have hs2 := SelbergClass.summable_pow_mul_hurwitzZetaNat (z := 1) (w := -z₂)
    (by norm_num) (by simpa using hz₂_lt)
  rw [show Complex.digamma z₁ - Complex.digamma z₂ = (z₁ - z₂) / (z₁ * z₂) +
      ((Complex.digamma (1 - (-z₁)) - Complex.digamma 1) -
        (Complex.digamma (1 - (-z₂)) - Complex.digamma 1)) by
      rw [show (1 : ℂ) - (-z₁) = z₁ + 1 by ring, show (1 : ℂ) - (-z₂) = z₂ + 1 by ring,
        Complex.digamma_apply_add_one z₁ (hnonneg hz₁_lt hz₁_ne),
        Complex.digamma_apply_add_one z₂ (hnonneg hz₂_lt hz₂_ne)]
      field_simp [hz₁_ne, hz₂_ne]; ring,
    SelbergClass.digamma_sub_digamma_eq_tsum (z := 1) (w := -z₁) (by norm_num)
      (by simpa using hz₁_lt),
    SelbergClass.digamma_sub_digamma_eq_tsum (z := 1) (w := -z₂) (by norm_num)
      (by simpa using hz₂_lt),
    ← tsum_neg, ← tsum_neg, ← (Summable.neg hs1).tsum_sub (Summable.neg hs2)]
  refine congrArg ((z₁ - z₂) / (z₁ * z₂) + ·) (tsum_congr fun n ↦ ?_)
  rw [hurwitzZetaNat_one_eq_riemannZeta n, show -z₁ = (-1 : ℂ) * z₁ by ring,
    show -z₂ = (-1 : ℂ) * z₂ by ring, mul_pow, mul_pow,
    show (-1 : ℂ) ^ (n + 2) = -((-1 : ℂ) ^ (n + 1)) by rw [pow_succ]; ring]
  ring

/-- The small-wavevector hyperbolic cotangent series is `Summable` on `‖z‖ < 4π`
(`eq (300–311)`). -/
theorem summable_smallK_coth_resummation {z : ℂ} (hz : ‖z‖ < 4 * Real.pi) :
    Summable fun n : ℕ ↦ riemannZeta (2 * (n + 1)) * (z / (4 * Real.pi)) ^ (2 * (n + 1)) *
      (-Complex.I) ^ (2 * (n + 1)) := by
  have hsum2 : Summable fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2 :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).comp_injective
      Nat.succ_injective).congr fun m ↦ by simp [Nat.cast_succ]
  have hr : ‖z / (4 * Real.pi)‖ ^ 2 < 1 := by
    rw [norm_div, show (4 : ℂ) * Real.pi = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).mpr hz) two_ne_zero
  have hgeom : Summable fun n : ℕ ↦ (∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 2) *
      (‖z / (4 * Real.pi)‖ ^ 2) ^ (n + 1) :=
    ((summable_geometric_of_lt_one (sq_nonneg _) hr).comp_injective
      Nat.succ_injective).mul_left _
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  have hzeta : ‖riemannZeta (2 * (n + 1))‖ ≤ ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
    have hz_eq : riemannZeta (2 * (n + 1)) =
        ∑' m : ℕ, (1 : ℂ) / ((m : ℂ) + 1) ^ (2 * (n + 1)) := by
      rw [show (2 * ((n : ℂ) + 1)) = (((2 * (n + 1) : ℕ) : ℂ)) by push_cast; rfl,
        zeta_eq_tsum_one_div_nat_add_one_cpow
          (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])]
      exact tsum_congr fun m ↦ by rw [Complex.cpow_natCast]
    have hle (m : ℕ) : ‖(1 : ℂ) / ((m : ℂ) + 1) ^ (2 * (n + 1))‖ ≤
        (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
      rw [norm_div, norm_one, norm_pow,
        show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by omega))
    have hs : Summable fun m : ℕ ↦ ‖(1 : ℂ) / ((m : ℂ) + 1) ^ (2 * (n + 1))‖ :=
      hsum2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    rw [hz_eq]
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hsum2)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
    show ‖z / (4 * Real.pi)‖ ^ (2 * (n + 1)) = (‖z / (4 * Real.pi)‖ ^ 2) ^ (n + 1) by
      rw [← pow_mul]]
  exact mul_le_mul_of_nonneg_right hzeta (by positivity)

/-- Resums the small-wavevector hyperbolic cotangent series on `‖z‖ < 4π` (`eq (300–311)`). -/
theorem smallK_coth_resummation {z : ℂ} (hz : ‖z‖ < 4 * Real.pi) :
    1 - 2 * ∑' n : ℕ, riemannZeta (2 * (n + 1)) * (z / (4 * Real.pi)) ^ (2 * (n + 1)) *
        (-Complex.I) ^ (2 * (n + 1)) =
      Complex.mulCoth (z / 4) := by
  by_cases hz0 : z = 0; · subst hz0; simp
  let x : ℂ := Complex.I * (z / (4 * Real.pi))
  have hx0 : x ≠ 0 := mul_ne_zero Complex.I_ne_zero (div_ne_zero hz0
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hx_lt : ‖x‖ < 1 := by
    dsimp [x]; rw [norm_mul, Complex.norm_I, one_mul, norm_div,
      show (4 : ℂ) * Real.pi = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]; exact (div_lt_one (by positivity)).mpr hz
  have hx_ic : x ∈ Complex.integerComplement := fun ⟨m, hm⟩ ↦ by
    by_cases hm0 : m = 0; · exact hx0 (by simpa [hm0] using hm.symm)
    · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      linarith [show ‖x‖ = |(m : ℝ)| by
        rw [← hm, show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
        exact Real.norm_eq_abs _]
  have hcot := congrArg (x * ·) (cot_series_rep' hx_ic)
  have hmc : x * (Real.pi * Complex.cot (Real.pi * x) - 1 / x) = Complex.mulCoth (z / 4) - 1 := by
    have hpx : (Real.pi : ℂ) * x = Complex.I * (z / 4) := by dsimp [x]; field_simp [Real.pi_ne_zero]
    rw [mul_sub, mul_one_div_cancel hx0, show x * (Real.pi * Complex.cot (Real.pi * x)) =
        (Real.pi * x) * Complex.cot (Real.pi * x) by ring, hpx,
      Complex.mulCoth_of_ne_zero (div_ne_zero hz0 (by norm_num)), Complex.coth_def,
      Complex.cot_eq_cos_div_sin, show Complex.I * (z / 4) = (z / 4) * Complex.I by ring,
      Complex.cos_mul_I, Complex.sin_mul_I]
    by_cases hsh : Complex.sinh (z / 4) = 0 <;> [simp [hsh]; field_simp [hsh, Complex.I_ne_zero]]
  rw [hmc, ← tsum_mul_left] at hcot
  have hm_norm (m : ℕ) : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
    rw [show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  let G : ℕ → ℕ → ℂ := fun n m ↦ -2 * (x / ((m : ℂ) + 1)) ^ (2 * (n + 1))
  have hrow (m : ℕ) : HasSum (fun n : ℕ ↦ G n m)
      (x * (1 / (x - ((m : ℂ) + 1)) + 1 / (x + ((m : ℂ) + 1)))) := by
    let r : ℂ := x / ((m : ℂ) + 1)
    have hm1 : (1 : ℝ) ≤ ‖(m : ℂ) + 1‖ := by rw [hm_norm]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hr_lt : ‖r ^ 2‖ < 1 := by
      rw [norm_pow, norm_div]; exact pow_lt_one₀ (by positivity)
        ((div_lt_one (by positivity : 0 < ‖(m : ℂ) + 1‖)).mpr (hx_lt.trans_le hm1)) two_ne_zero
    have hm_sub : x - ((m : ℂ) + 1) ≠ 0 :=
      fun h ↦ by linarith [(by rw [sub_eq_zero.mp h] : ‖x‖ = ‖(m : ℂ) + 1‖)]
    have hm_add : x + ((m : ℂ) + 1) ≠ 0 :=
      fun h ↦ by linarith [(by rw [add_eq_zero_iff_eq_neg.mp h, norm_neg] : ‖x‖ = ‖(m : ℂ) + 1‖)]
    have hm_pos : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos m).ne'
    have hden_sq : ((m : ℂ) + 1) ^ 2 - x ^ 2 ≠ 0 := by
      rw [show ((m : ℂ) + 1) ^ 2 - x ^ 2 = -((x - ((m : ℂ) + 1)) * (x + ((m : ℂ) + 1))) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero hm_sub hm_add)
    have hg := (hasSum_geometric_of_norm_lt_one hr_lt).mul_left (-2 * r ^ 2)
    rw [show -2 * r ^ 2 * (1 - r ^ 2)⁻¹ =
        x * (1 / (x - ((m : ℂ) + 1)) + 1 / (x + ((m : ℂ) + 1))) by
      dsimp only [r]; rw [div_pow, one_sub_div (pow_ne_zero 2 hm_pos)]
      field_simp [hm_pos, hm_sub, hm_add, hden_sq]; ring] at hg
    exact hg.congr_fun fun n ↦ by
      dsimp only [G, r]; rw [← pow_mul, mul_add, mul_one, pow_add, pow_mul]; ring
  have hnorm_G (n m : ℕ) : ‖G n m‖ ≤ (2 * ‖x‖ ^ (2 * (n + 1))) * (1 / ((m : ℝ) + 1) ^ 2) := by
    dsimp only [G]; rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow, norm_div,
      hm_norm m, div_pow, mul_one_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by omega))
  have hsum2 : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2 :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).comp_injective
      Nat.succ_injective).congr (fun m ↦ by simp [Nat.cast_succ])
  have hcol_norm (n : ℕ) : Summable fun m : ℕ ↦ ‖G n m‖ :=
    (hsum2.mul_left (2 * ‖x‖ ^ (2 * (n + 1)))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hnorm_G n)
  have hg_prod : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry G p‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]; refine ⟨hcol_norm, ?_⟩
    refine ((summable_geometric_of_lt_one (sq_nonneg _) (pow_lt_one₀ (norm_nonneg x) hx_lt
        two_ne_zero)).mul_left (2 * (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2) * ‖x‖ ^ 2)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hle := (hcol_norm n).tsum_le_tsum (hnorm_G n) (hsum2.mul_left _)
    rw [tsum_mul_left] at hle; exact hle.trans_eq (by rw [mul_add, mul_one, pow_add, pow_mul]; ring)
  have hcol_val (n : ℕ) : ∑' m : ℕ, G n m = -2 * (riemannZeta (2 * (n + 1)) *
      (z / (4 * Real.pi)) ^ (2 * (n + 1)) * (-Complex.I) ^ (2 * (n + 1))) := by
    have hz_eq : riemannZeta (2 * (n + 1)) = ∑' m : ℕ, 1 / ((m : ℂ) + 1) ^ (2 * (n + 1)) := by
      rw [show (2 * ((n : ℂ) + 1)) = (((2 * (n + 1) : ℕ) : ℂ)) by push_cast; rfl,
        zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])]
      exact tsum_congr fun m ↦ by rw [Complex.cpow_natCast]
    have hpow : x ^ (2 * (n + 1)) =
        (z / (4 * Real.pi)) ^ (2 * (n + 1)) * (-Complex.I) ^ (2 * (n + 1)) := by
      dsimp only [x]; rw [mul_pow, mul_comm (Complex.I ^ _)]; congr 1; simp only [pow_mul, neg_sq]
    rw [show (fun m : ℕ ↦ G n m) = fun m : ℕ ↦ (-2 * x ^ (2 * (n + 1))) *
        (1 / ((m : ℂ) + 1) ^ (2 * (n + 1))) by
      ext m; dsimp [G]; rw [div_pow, mul_one_div]; ring, tsum_mul_left, ← hz_eq, hpow]; ring
  rw [tsum_congr fun m ↦ (hrow m).tsum_eq.symm, hg_prod.of_norm.tsum_comm'
    (fun n ↦ (hcol_norm n).of_norm) (fun m ↦ (hrow m).summable)] at hcot
  simp_rw [hcol_val, tsum_mul_left] at hcot; linear_combination -hcot

/-- The `ħβ`-`ω` series in `smallK_coth_resummation_eq` is `Summable` for `‖hb * ω‖ < 4π`
(`eq (301–309)`). -/
theorem summable_smallK_coth_resummation_eq {hb ω : ℂ} (h : ‖hb * ω‖ < 4 * Real.pi) :
    Summable fun n : ℕ ↦ riemannZeta (2 * (n + 1)) * (hb / (8 * Real.pi)) ^ (2 * (n + 1)) *
      (-2 * Complex.I * ω) ^ (2 * (n + 1)) := by
  refine (summable_smallK_coth_resummation h).congr fun n ↦ ?_
  symm
  rw [mul_assoc, show (hb / (8 * Real.pi)) ^ (2 * (n + 1)) * (-2 * Complex.I * ω) ^ (2 * (n + 1)) =
      (hb * ω / (4 * Real.pi)) ^ (2 * (n + 1)) * (-Complex.I) ^ (2 * (n + 1)) by
    rw [← mul_pow, ← mul_pow]; congr 1; ring, ← mul_assoc]

/-- Expresses `smallK_coth_resummation` in terms of `ħβ` and `ω` (`eq (301–309)`). -/
theorem smallK_coth_resummation_eq {hb ω : ℂ} (h : ‖hb * ω‖ < 4 * Real.pi) :
    1 - 2 * ∑' n : ℕ, riemannZeta (2 * (n + 1)) * (hb / (8 * Real.pi)) ^ (2 * (n + 1)) *
        (-2 * Complex.I * ω) ^ (2 * (n + 1)) = Complex.mulCoth (hb * ω / 4) := by
  rw [← smallK_coth_resummation h]; congr 2; refine tsum_congr fun n ↦ ?_
  rw [mul_assoc, show (hb / (8 * Real.pi)) ^ (2 * (n + 1)) * (-2 * Complex.I * ω) ^ (2 * (n + 1)) =
      (hb * ω / (4 * Real.pi)) ^ (2 * (n + 1)) * (-Complex.I) ^ (2 * (n + 1)) by
    rw [← mul_pow, ← mul_pow]; congr 1; ring, ← mul_assoc]

end

end Papers.arxiv_2601_22140
