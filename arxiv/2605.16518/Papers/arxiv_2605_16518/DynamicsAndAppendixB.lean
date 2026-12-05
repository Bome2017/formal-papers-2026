module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Cañas, Daniel A. Bonilla, J.
   Bernal, A. Martín-Ruiz, "Exact classical emergence from high-energy quantum superpositions",
   arXiv:2605.16518 (v1), https://arxiv.org/abs/2605.16518, DOI:
   https://doi.org/10.1016/j.physleta.2026.131810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16518.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Dynamical Correspondence and Appendix B Identities (`arxiv-2605.16518`)

Formalizes Section 6 (`Sec:Time`, Eq. 672–736) and Appendix B (Eq. 855–928) of
Cañas–Bonilla–Bernal–Martín-Ruiz (`arXiv:2605.16518v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology intervalIntegral

namespace Papers.arxiv_2605_16518

/-! ### Appendix B: Exact Closed Form for `S_t(N, ω)` (Eq. 855–928) -/

/-- Splitting of the Appendix B generating function `F_N(ξ)` into truncated polylogarithms of
weights `2` and `1` (Eq. (863)). -/
theorem appendixBGenFun_split (N : ℕ) (xi : ℂ) :
    appendixBGenFun N xi =
      ((N : ℂ) + 1) * (∑ alpha ∈ Finset.Icc 1 N, xi ^ alpha / (alpha : ℂ) ^ 2) -
        ∑ alpha ∈ Finset.Icc 1 N, xi ^ alpha / (alpha : ℂ) := by
  rw [appendixBGenFun_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun alpha halpha ↦ ?_
  have halpha0 : (alpha : ℂ) ≠ 0 := by
    have h1 : 0 < alpha := (Finset.mem_Icc.mp halpha).1
    exact_mod_cast h1.ne'
  push_cast
  field_simp [halpha0]
  ring

/-- Representation of the truncated polylogarithmic series `∑_{α=1}^N ξ^α / α^s` in terms of
`TauCeti.Polylog.polylog` and `lerchUnit` (Eq. (867)). -/
theorem truncated_polylog_eq_lerchUnit (N s : ℕ) {xi : ℂ} (hxi : xi ≠ 0) :
    ∑ alpha ∈ Finset.Icc 1 N, xi ^ alpha / (alpha : ℂ) ^ s =
      TauCeti.Polylog.polylog (s : ℤ) xi - xi ^ (N + 1) * lerchUnit xi s (N + 1) := by
  rw [lerchUnit_def, Nat.add_sub_cancel, ← mul_assoc, ← zpow_natCast xi (N + 1),
    ← zpow_add₀ hxi, add_neg_cancel, zpow_zero, one_mul]
  ring

private lemma tauCeti_polylog_eq_complex_polylog {xi : ℂ} (hxi1 : ‖xi‖ < 1)
    {s : ℕ} (hs : s = 1 ∨ s = 2) :
    TauCeti.Polylog.polylog (s : ℤ) xi = Complex.polylog (s : ℂ) xi := by
  rcases hs with rfl | rfl
  · simpa using (Complex.polylog_one_eq_tauCeti hxi1).symm
  · have h1 := TauCeti.Polylog.hasSum_polylog_two hxi1.le
    have h2 : HasSum (fun n : ℕ ↦ xi ^ (n + 1) / ((n + 1 : ℂ) ^ 2))
        (Complex.polylog ((2 : ℕ) : ℂ) xi) := by
      refine (Complex.hasSum_polylog ((2 : ℕ) : ℂ) hxi1).congr_fun fun n ↦ ?_
      rw [Complex.cpow_natCast]
    exact h1.unique h2

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ k ∈ Finset.range m, f (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), Finset.sum_range_succ, ih]

/-- On the punctured open unit disc `0 < ‖ξ‖ < 1`, for `s ∈ {1, 2}` and `a ≥ 1`, `lerchUnit xi s a`
agrees with `Complex.lerchPhi xi (s : ℂ) (a : ℂ)`. -/
theorem lerchUnit_eq_lerchPhi {xi : ℂ} (hxi0 : 0 < ‖xi‖) (hxi1 : ‖xi‖ < 1)
    {s a : ℕ} (hs : s = 1 ∨ s = 2) (ha : 1 ≤ a) :
    lerchUnit xi s a = Complex.lerchPhi xi (s : ℂ) (a : ℂ) := by
  have hxi_ne : xi ≠ 0 := norm_pos_iff.mp hxi0
  have hshift := Complex.lerchPhi_add_nat_third_of_norm_lt_one hxi1 (s : ℂ) (1 : ℂ) (a - 1)
  have h1a : (1 : ℂ) + ((a - 1 : ℕ) : ℂ) = (a : ℂ) := by
    exact_mod_cast Nat.add_sub_of_le ha
  rw [h1a] at hshift
  have hmul := congr_arg (xi * ·) hshift
  rw [Complex.lerchPhi_one_mul_eq_polylog (s : ℂ) hxi1,
    ← tauCeti_polylog_eq_complex_polylog hxi1 hs, mul_add, Finset.mul_sum] at hmul
  have hsum :
      (∑ k ∈ Finset.range (a - 1), xi * (xi ^ k * (1 + (k : ℂ)) ^ (-(s : ℂ)))) =
        ∑ m ∈ Finset.Icc 1 (a - 1), xi ^ m / (m : ℂ) ^ s := by
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (1 : ℂ) + (k : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_neg, Complex.cpow_natCast, pow_succ', div_eq_mul_inv, mul_assoc]
  have hpow : xi * (xi ^ (a - 1) * Complex.lerchPhi xi (s : ℂ) (a : ℂ)) =
      xi ^ a * Complex.lerchPhi xi (s : ℂ) (a : ℂ) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha]
  rw [hsum, hpow] at hmul
  rw [lerchUnit_def]
  have hsub :
      TauCeti.Polylog.polylog (s : ℤ) xi -
          ∑ m ∈ Finset.Icc 1 (a - 1), xi ^ m / (m : ℂ) ^ s =
        xi ^ a * Complex.lerchPhi xi (s : ℂ) (a : ℂ) := by
    linear_combination hmul
  rw [hsub, ← mul_assoc, ← zpow_natCast xi a, ← zpow_add₀ hxi_ne, neg_add_cancel, zpow_zero,
    one_mul]

/-- Radial boundary limit of `Complex.lerchPhi` to `lerchUnit` on the unit circle away from `1`
for `s ∈ {1, 2}` and `a ≥ 1`. -/
theorem tendsto_lerchPhi_radial_eq_lerchUnit {xi : ℂ} (hxi_norm : ‖xi‖ = 1) (hxi_ne : xi ≠ 1)
    {s a : ℕ} (hs : s = 1 ∨ s = 2) (ha : 1 ≤ a) :
    Tendsto (fun r : ℝ ↦ Complex.lerchPhi ((r : ℂ) * xi) (s : ℂ) (a : ℂ))
      (𝓝[<] 1) (𝓝 (lerchUnit xi s a)) := by
  have hxi0 : xi ≠ 0 := by
    intro h
    rw [h, norm_zero] at hxi_norm
    norm_num at hxi_norm
  have h_arg : Tendsto (fun r : ℝ ↦ (r : ℂ) * xi) (𝓝[<] 1) (𝓝 xi) := by
    have hcont : Continuous (fun r : ℝ ↦ (r : ℂ) * xi) := by fun_prop
    simpa using ((hcont.continuousAt (x := (1 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
  have h_zpow : Tendsto (fun r : ℝ ↦ ((r : ℂ) * xi) ^ (-(a : ℤ))) (𝓝[<] 1)
      (𝓝 (xi ^ (-(a : ℤ)))) :=
    ((continuousAt_zpow₀ xi (-(a : ℤ)) (Or.inl hxi0)).tendsto).comp h_arg
  have h_sum : Tendsto (fun r : ℝ ↦
        ∑ m ∈ Finset.Icc 1 (a - 1), ((r : ℂ) * xi) ^ m / (m : ℂ) ^ s)
      (𝓝[<] 1) (𝓝 (∑ m ∈ Finset.Icc 1 (a - 1), xi ^ m / (m : ℂ) ^ s)) := by
    have hcont : Continuous (fun w : ℂ ↦ ∑ m ∈ Finset.Icc 1 (a - 1), w ^ m / (m : ℂ) ^ s) := by
      fun_prop
    exact (hcont.continuousAt.tendsto).comp h_arg
  have h_poly : Tendsto (fun r : ℝ ↦ TauCeti.Polylog.polylog (s : ℤ) ((r : ℂ) * xi))
      (𝓝[<] 1) (𝓝 (TauCeti.Polylog.polylog (s : ℤ) xi)) := by
    rcases hs with rfl | rfl
    · have hre_lt : xi.re < 1 := by
        have hsq : xi.re ^ 2 + xi.im ^ 2 = 1 := by
          calc xi.re ^ 2 + xi.im ^ 2 = Complex.normSq xi := by
                rw [Complex.normSq_apply]; ring
            _ = ‖xi‖ ^ 2 := Complex.normSq_eq_norm_sq xi
            _ = 1 := by rw [hxi_norm, one_pow]
        by_contra hle
        push Not at hle
        have hle1 : xi.re ≤ 1 := by simpa [hxi_norm] using Complex.re_le_norm xi
        have hre1 : xi.re = 1 := le_antisymm hle1 hle
        have him0 : xi.im = 0 := by nlinarith
        exact hxi_ne (Complex.ext hre1 him0)
      have hslit : 1 - xi ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      have hcont : ContinuousAt (fun w : ℂ ↦ -Complex.log (1 - w)) xi :=
        ((continuousAt_clog hslit).comp (by fun_prop)).neg
      simp only [Nat.cast_one, TauCeti.Polylog.polylog_one]
      exact hcont.tendsto.comp h_arg
    · have hmem : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * xi ∈ Metric.closedBall (0 : ℂ) 1 := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_of_nonneg hr.1.le,
          hxi_norm, mul_one]
        exact hr.2.le
      have hxi_cb : xi ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hxi_norm]
      have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) * xi) (𝓝[<] 1)
          (𝓝[Metric.closedBall (0 : ℂ) 1] xi) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_arg hmem
      exact (TauCeti.Polylog.continuousOn_polylog_two_closedBall xi hxi_cb).tendsto.comp htend
  have h_lerch : Tendsto (fun r : ℝ ↦ lerchUnit ((r : ℂ) * xi) s a) (𝓝[<] 1)
      (𝓝 (lerchUnit xi s a)) := by
    simpa only [lerchUnit_def] using h_zpow.mul (h_poly.sub h_sum)
  refine h_lerch.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hnorm : ‖(r : ℂ) * xi‖ = r := by
    rw [norm_mul, Complex.norm_of_nonneg hr.1.le, hxi_norm, mul_one]
  exact lerchUnit_eq_lerchPhi (by rw [hnorm]; exact hr.1) (by rw [hnorm]; exact hr.2) hs ha

/-- Exact representation of `F_N(ξ)` via `TauCeti.Polylog.polylog` and `lerchUnit`
(Eq. (871)–(872)). -/
theorem appendixBGenFun_eq_polylog_lerch (N : ℕ) {xi : ℂ} (hxi : xi ≠ 0) :
    appendixBGenFun N xi =
      ((N : ℂ) + 1) *
          (TauCeti.Polylog.polylog 2 xi - xi ^ (N + 1) * lerchUnit xi 2 (N + 1)) -
        (TauCeti.Polylog.polylog 1 xi - xi ^ (N + 1) * lerchUnit xi 1 (N + 1)) := by
  have h2 := truncated_polylog_eq_lerchUnit N 2 hxi
  have h1 := truncated_polylog_eq_lerchUnit N 1 hxi
  simp only [Nat.cast_ofNat] at h2
  simp only [Nat.cast_one, pow_one] at h1
  rw [appendixBGenFun_split, ← h2, ← h1]

/-- Exact representation of the oscillatory sum `S_t(N, ω)` in terms of `appendixBGenFun`
(Eq. (861)). -/
theorem oscillatoryExpectSum_eq_genFun_combo (N : ℕ) (omega : ℝ) :
    let z : ℂ := Complex.exp (Complex.I * (omega : ℂ))
    (oscillatoryExpectSum N omega : ℂ) =
      (1 / 2 : ℂ) *
        (appendixBGenFun N (-z) - appendixBGenFun N z +
          appendixBGenFun N (-z⁻¹) - appendixBGenFun N z⁻¹) := by
  intro z
  rw [oscillatoryExpectSum_def, appendixBGenFun_def, appendixBGenFun_def, appendixBGenFun_def,
    appendixBGenFun_def]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_neg]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun alpha halpha ↦ ?_
  have halpha0 : (alpha : ℂ) ≠ 0 := by
    have h1 : 0 < alpha := (Finset.mem_Icc.mp halpha).1
    exact_mod_cast h1.ne'
  have hcos : ((Real.cos (omega * (alpha : ℝ)) : ℝ) : ℂ) =
      (z ^ alpha + z⁻¹ ^ alpha) / 2 := by
    have hmul : ((omega * (alpha : ℝ) : ℝ) : ℂ) = (alpha : ℂ) * (omega : ℂ) := by
      push_cast; ring
    rw [Complex.ofReal_cos, Complex.cos, hmul]
    have hz1 : Complex.exp ((alpha : ℂ) * (omega : ℂ) * Complex.I) = z ^ alpha := by
      rw [show (alpha : ℂ) * (omega : ℂ) * Complex.I = (alpha : ℕ) * (Complex.I * (omega : ℂ)) by
        ring, Complex.exp_nat_mul]
    have hz2 : Complex.exp (-((alpha : ℂ) * (omega : ℂ)) * Complex.I) = z⁻¹ ^ alpha := by
      rw [show -((alpha : ℂ) * (omega : ℂ)) * Complex.I =
          (alpha : ℕ) * (-(Complex.I * (omega : ℂ))) by ring, Complex.exp_nat_mul,
        Complex.exp_neg]
    rw [hz1, hz2]
  have hneg1 : (-z) ^ alpha = (-1 : ℂ) ^ alpha * z ^ alpha := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hneg2 : (-z⁻¹) ^ alpha = (-1 : ℂ) ^ alpha * z⁻¹ ^ alpha := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hcos, hneg1, hneg2]
  field_simp [halpha0]
  ring

/-- Logarithmic identity on the unit circle away from `±1`:
`artanh z + arcoth z = (1/2) * (-Li_1(-z) + Li_1(z) - Li_1(-z⁻¹) + Li_1(z⁻¹))`. -/
theorem complexArtanh_add_complexArcoth_eq {omega : ℝ}
    (hz1 : Complex.exp (Complex.I * (omega : ℂ)) ≠ 1)
    (hzneg1 : Complex.exp (Complex.I * (omega : ℂ)) ≠ -1) :
    let z : ℂ := Complex.exp (Complex.I * (omega : ℂ))
    complexArtanh z + complexArcoth z =
      (1 / 2 : ℂ) *
        (-TauCeti.Polylog.polylog 1 (-z) + TauCeti.Polylog.polylog 1 z -
          TauCeti.Polylog.polylog 1 (-z⁻¹) + TauCeti.Polylog.polylog 1 z⁻¹) := by
  intro z
  have hz_re : z.re = Real.cos omega := by
    rw [show z = Complex.exp ((omega : ℂ) * Complex.I) by simp [z, mul_comm],
      Complex.exp_ofReal_mul_I_re]
  have hz_im : z.im = Real.sin omega := by
    rw [show z = Complex.exp ((omega : ℂ) * Complex.I) by simp [z, mul_comm],
      Complex.exp_ofReal_mul_I_im]
  have hz_conj : z⁻¹ = starRingEnd ℂ z := by
    rw [← Complex.exp_neg, ← Complex.exp_conj]
    simp
  have hsin_ne : Real.sin omega ≠ 0 := by
    intro hsin
    have hcos_sq : Real.cos omega ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq omega]
    rcases sq_eq_one_iff.mp hcos_sq with hcos1 | hcosneg1
    · apply hz1
      exact Complex.ext (by rw [hz_re, hcos1]; rfl) (by rw [hz_im, hsin]; rfl)
    · apply hzneg1
      exact Complex.ext (by rw [hz_re, hcosneg1]; simp) (by rw [hz_im, hsin]; simp)
  have hcos_lt : |Real.cos omega| < 1 := by
    rw [← sq_lt_one_iff₀ (abs_nonneg _), sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq omega, sq_pos_of_ne_zero hsin_ne]
  have h1z_pos : 0 < (1 + z).re := by
    have : -1 < Real.cos omega := (abs_lt.mp hcos_lt).1
    simp [hz_re]; linarith
  have h1mz_pos : 0 < (1 - z).re := by
    have : Real.cos omega < 1 := (abs_lt.mp hcos_lt).2
    simp [hz_re]; linarith
  have h1z_arg : (1 + z).arg ≠ Real.pi := by
    rw [ne_eq, Complex.arg_eq_pi_iff]; push Not; intro hlt; linarith
  have h1mz_arg : (1 - z).arg ≠ Real.pi := by
    rw [ne_eq, Complex.arg_eq_pi_iff]; push Not; intro hlt; linarith
  have hlog_add :
      Complex.log (1 + z) + Complex.log (1 + z⁻¹) = 2 * (Real.log ‖1 + z‖ : ℂ) := by
    rw [hz_conj, show 1 + starRingEnd ℂ z = starRingEnd ℂ (1 + z) by simp,
      Complex.log_conj _ h1z_arg, Complex.add_conj, Complex.log_re]
    push_cast; ring
  have hlog_sub :
      Complex.log (1 - z) + Complex.log (1 - z⁻¹) = 2 * (Real.log ‖1 - z‖ : ℂ) := by
    rw [hz_conj, show 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) by simp,
      Complex.log_conj _ h1mz_arg, Complex.add_conj, Complex.log_re]
    push_cast; ring
  have hrhs :
      (1 / 2 : ℂ) *
          (-TauCeti.Polylog.polylog 1 (-z) + TauCeti.Polylog.polylog 1 z -
            TauCeti.Polylog.polylog 1 (-z⁻¹) + TauCeti.Polylog.polylog 1 z⁻¹) =
        (Real.log (‖1 + z‖ / ‖1 - z‖) : ℂ) := by
    simp only [TauCeti.Polylog.polylog_one, sub_neg_eq_add]
    have hsplit :
        (Complex.log (1 + z) + Complex.log (1 + z⁻¹)) -
            (Complex.log (1 - z) + Complex.log (1 - z⁻¹)) =
          2 * (Real.log ‖1 + z‖ : ℂ) - 2 * (Real.log ‖1 - z‖ : ℂ) := by
      rw [hlog_add, hlog_sub]
    have h1z_ne : ‖1 + z‖ ≠ 0 := by
      intro h; rw [norm_eq_zero] at h; rw [h] at h1z_pos; simp at h1z_pos
    have h1mz_ne : ‖1 - z‖ ≠ 0 := by
      intro h; rw [norm_eq_zero] at h; rw [h] at h1mz_pos; simp at h1mz_pos
    rw [Real.log_div h1z_ne h1mz_ne, Complex.ofReal_sub]
    linear_combination (1 / 2 : ℂ) * hsplit
  have h1mz_ne_c : (1 - z : ℂ) ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1mc : 1 - Real.cos omega ≠ 0 := by
    have := (abs_lt.mp hcos_lt).2; linarith
  have hmul : (1 + z) / (1 - z) =
      ((Real.sin omega / (1 - Real.cos omega) : ℝ) : ℂ) * Complex.I := by
    apply (div_eq_iff h1mz_ne_c).mpr
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, hz_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.sub_im, Complex.one_im, hz_im]
      field_simp [h1mc]
      nlinarith [Real.sin_sq_add_cos_sq omega]
    · simp only [Complex.add_im, Complex.one_im, hz_im, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, hz_re]
      field_simp [h1mc]
      ring
  have hw_re : ((1 + z) / (1 - z)).re = 0 := by
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hw_im : ((1 + z) / (1 - z)).im ≠ 0 := by
    rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simpa using div_ne_zero hsin_ne h1mc
  have hw_conj : (z + 1) / (z - 1) = starRingEnd ℂ ((1 + z) / (1 - z)) := by
    have hneg : (z + 1) / (z - 1) = -((1 + z) / (1 - z)) := by
      have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp [hz1', h1mz_ne_c]
      ring
    rw [hneg]
    apply Complex.ext
    · rw [Complex.neg_re, Complex.conj_re, hw_re, neg_zero]
    · rw [Complex.neg_im, Complex.conj_im]
  have hw_arg : ((1 + z) / (1 - z)).arg ≠ Real.pi := by
    rw [ne_eq, Complex.arg_eq_pi_iff]; push Not; intro _; exact hw_im
  have hlhs : complexArtanh z + complexArcoth z = (Real.log (‖1 + z‖ / ‖1 - z‖) : ℂ) := by
    rw [complexArtanh_def, complexArcoth_def, hw_conj, Complex.log_conj _ hw_arg, ← mul_add,
      Complex.add_conj, Complex.log_re, norm_div]
    push_cast; ring
  rw [hlhs, hrhs]

private lemma lerchUnit_succ_mul (xi : ℂ) (s N : ℕ) (hxi : xi ≠ 0) (hN : 1 ≤ N) :
    xi ^ (N + 1) * lerchUnit xi s (N + 1) =
      xi ^ N * lerchUnit xi s N - xi ^ N / (N : ℂ) ^ s := by
  rw [lerchUnit_def, lerchUnit_def, Nat.add_sub_cancel]
  have hsum :
      ∑ m ∈ Finset.Icc 1 N, xi ^ m / (m : ℂ) ^ s =
        (∑ m ∈ Finset.Icc 1 (N - 1), xi ^ m / (m : ℂ) ^ s) + xi ^ N / (N : ℂ) ^ s := by
    have hsub : N - 1 + 1 = N := Nat.sub_add_cancel hN
    conv_lhs => rw [← hsub, Finset.sum_Icc_succ_top (Nat.succ_pos (N - 1)), hsub]
  have hpow1 : xi ^ (N + 1) * xi ^ (-((N + 1 : ℕ) : ℤ)) = 1 := by
    rw [← zpow_natCast xi (N + 1), ← zpow_add₀ hxi, add_neg_cancel, zpow_zero]
  have hpow2 : xi ^ N * xi ^ (-(N : ℤ)) = 1 := by
    rw [← zpow_natCast xi N, ← zpow_add₀ hxi, add_neg_cancel, zpow_zero]
  rw [hsum, ← mul_assoc, hpow1, ← mul_assoc, hpow2, one_mul, one_mul]
  ring

private lemma exp_I_mul_ne_one_and_neg_one {omega : ℝ}
    (homega : ∀ k : ℤ, omega ≠ (k : ℝ) * Real.pi) :
    Complex.exp (Complex.I * (omega : ℂ)) ≠ 1 ∧
      Complex.exp (Complex.I * (omega : ℂ)) ≠ -1 := by
  refine ⟨?_, ?_⟩
  · intro h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    apply homega (2 * k)
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hk' : (omega : ℂ) = ((2 * k : ℤ) : ℂ) * (Real.pi : ℂ) := by
      apply mul_left_cancel₀ hI
      rw [hk]
      push_cast
      ring
    exact_mod_cast hk'
  · intro h
    have h' : Complex.exp (Complex.I * ((omega - Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, h, mul_comm Complex.I,
        Complex.exp_pi_mul_I]
      norm_num
    rw [Complex.exp_eq_one_iff] at h'
    rcases h' with ⟨k, hk⟩
    apply homega (2 * k + 1)
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hk'' : (omega : ℂ) - (Real.pi : ℂ) = ((2 * k : ℤ) : ℂ) * (Real.pi : ℂ) := by
      apply mul_left_cancel₀ hI
      rw [← Complex.ofReal_sub, hk]
      push_cast
      ring
    have hreal : omega - Real.pi = ((2 * k : ℤ) : ℝ) * Real.pi := by exact_mod_cast hk''
    push_cast at hreal ⊢
    linarith

/-- Exact closed-form evaluation of `S_t(N, ω)` for even `N ≥ 2` and `ω ∉ π ℤ`
(Eq. (876)–(928)). -/
theorem appendixBClosedForm_eq_oscillatoryExpectSum {N : ℕ} (hN_even : Even N) (hN : 2 ≤ N)
    {omega : ℝ} (homega : ∀ k : ℤ, omega ≠ (k : ℝ) * Real.pi) :
    appendixBClosedForm N omega = (oscillatoryExpectSum N omega : ℂ) := by
  obtain ⟨hz1, hzneg1⟩ := exp_I_mul_ne_one_and_neg_one homega
  set z : ℂ := Complex.exp (Complex.I * (omega : ℂ))
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hzi_ne : z⁻¹ ≠ 0 := inv_ne_zero hz_ne
  have hnegz_ne : -z ≠ 0 := neg_ne_zero.mpr hz_ne
  have hnegzi_ne : -z⁻¹ ≠ 0 := neg_ne_zero.mpr hzi_ne
  have hN1 : 1 ≤ N := by omega
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [oscillatoryExpectSum_eq_genFun_combo N omega]
  rw [appendixBGenFun_eq_polylog_lerch N hnegz_ne, appendixBGenFun_eq_polylog_lerch N hz_ne,
    appendixBGenFun_eq_polylog_lerch N hnegzi_ne, appendixBGenFun_eq_polylog_lerch N hzi_ne]
  rw [lerchUnit_succ_mul (-z) 2 N hnegz_ne hN1, lerchUnit_succ_mul (-z) 1 N hnegz_ne hN1,
    lerchUnit_succ_mul (-z⁻¹) 2 N hnegzi_ne hN1, lerchUnit_succ_mul (-z⁻¹) 1 N hnegzi_ne hN1]
  rw [hN_even.neg_pow z, hN_even.neg_pow (z⁻¹)]
  have hartanh : complexArtanh z + complexArcoth z =
      (1 / 2 : ℂ) *
        (-TauCeti.Polylog.polylog 1 (-z) + TauCeti.Polylog.polylog 1 z -
          TauCeti.Polylog.polylog 1 (-z⁻¹) + TauCeti.Polylog.polylog 1 z⁻¹) :=
    complexArtanh_add_complexArcoth_eq hz1 hzneg1
  rw [appendixBClosedForm_def]
  dsimp only []
  have hzi : Complex.exp (-Complex.I * (omega : ℂ)) = z⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hzN : Complex.exp (Complex.I * ((N : ℂ) * (omega : ℂ))) = z ^ N := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hz2N : Complex.exp (Complex.I * (2 * (N : ℂ) * (omega : ℂ))) = z ^ (2 * N) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hfac : Complex.exp (-Complex.I * ((N : ℂ) * (omega : ℂ) + (omega : ℂ))) = z⁻¹ ^ (N + 1) := by
    rw [show -Complex.I * ((N : ℂ) * (omega : ℂ) + (omega : ℂ)) =
        -(((N + 1 : ℕ) : ℂ) * (Complex.I * (omega : ℂ))) by push_cast; ring,
      Complex.exp_neg, Complex.exp_nat_mul, ← inv_pow]
  have hb2b : Complex.exp (Complex.I * (2 * (N : ℂ) * (omega : ℂ) + (omega : ℂ))) =
      z ^ (2 * N + 1) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hb2c : Complex.exp (Complex.I * ((N : ℂ) * (omega : ℂ) + (omega : ℂ))) = z ^ (N + 1) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [show Complex.exp (Complex.I * (omega : ℂ)) = z from rfl, hzi, hzN, hz2N, hfac, hb2b, hb2c,
    hartanh]
  have hpow2N : z ^ (2 * N) = z ^ N * z ^ N := by rw [← pow_add, two_mul]
  have hpow2N1 : z ^ (2 * N + 1) = z ^ N * z ^ N * z := by rw [pow_succ, hpow2N]
  have hpowN1 : z ^ (N + 1) = z ^ N * z := by rw [pow_succ]
  have hpowiN1 : z⁻¹ ^ (N + 1) = z⁻¹ ^ N * z⁻¹ := by rw [pow_succ]
  rw [hpow2N, hpow2N1, hpowN1, hpowiN1]
  have h2N2 : (2 * (N : ℂ) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hN_ne)
  rw [div_mul_eq_mul_div, div_eq_iff h2N2, inv_pow]
  field_simp [hz_ne, hN_ne]
  ring

/-- Real part of `appendixBClosedForm N omega` equals `oscillatoryExpectSum N omega`. -/
theorem appendixBClosedForm_re_eq_oscillatoryExpectSum {N : ℕ} (hN_even : Even N) (hN : 2 ≤ N)
    {omega : ℝ} (homega : ∀ k : ℤ, omega ≠ (k : ℝ) * Real.pi) :
    (appendixBClosedForm N omega).re = oscillatoryExpectSum N omega := by
  rw [appendixBClosedForm_eq_oscillatoryExpectSum hN_even hN homega, Complex.ofReal_re]

end Papers.arxiv_2605_16518
