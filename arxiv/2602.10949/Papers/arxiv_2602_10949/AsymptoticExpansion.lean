module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, Tassilo Schwarz, Samuel
   Kittle, "Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep
   Leaky ReLU Networks", arXiv:2602.10949 (v2), https://arxiv.org/abs/2602.10949v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_10949.AsymptoticExpansionHelpers
public import Papers.arxiv_2602_10949.Defs
public import Papers.arxiv_2602_10949.GaussianIntegral

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# High-Dimensional Asymptotic Expansion for the Gaussian Lyapunov Exponent

Asymptotic expansion of `I(d, α)` as `d → ∞`, tail concentration and moment bounds for the
normalized squared norm deviation `Δ_d`, second-order expansions for Gaussian and
scaled-orthogonal Leaky ReLU networks, and uniqueness checks for the `O(1/d)` coefficients
(`arXiv:2602.10949v2`).

- **Main declarations**: `lyapunovIntegral_asymptotic`, `lyapunovGaussian_asymptotic`,
  `lyapunovOrthogonal_asymptotic`, `heLyapunov_isBigO_inv`, `heLyapunov_tendsto_zero`,
  `lyapunovOrthogonal_tendsto`, `not_lyapunovIntegral_asymptotic_half_coeff`,
  `not_lyapunovGaussian_asymptotic_half_coeff`, `not_lyapunovOrthogonal_asymptotic_paper_coeff`.
- **Source correspondence (`arXiv:2602.10949v2`)**: `\label{AsymptoticExpansion}`
  (`main.tex:409-423`), `\label{AsymtoticExpansionIdalpha}` (`main.tex:412`),
  `\label{AsymtoticExpansionGaussian}` (`main.tex:418`),
  `\label{AsymtoticExpansionOrthogonal}` (`main.tex:421`).
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10949
open MeasureTheory ProbabilityTheory Topology Set Filter Asymptotics
open scoped Papers.arxiv_2602_10949

/-! ### 4. Theorem `AsymptoticExpansion`, Corollaries, and Coefficient Sharpness -/

private lemma abs_log_one_add_sub_cubic_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)| ≤ 2 * u ^ 4 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u)
    (by simpa [abs_neg] using hu.trans_lt (by norm_num)) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_neg_eq_add, abs_neg] at h
  have hrew : (-u) ^ 1 / 1 + (-u) ^ 2 / (1 + 1) + (-u) ^ 3 / (2 + 1) + Real.log (1 + u) =
      Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3) := by ring
  rw [hrew] at h
  have hden : (1 / 2 : ℝ) ≤ 1 - |u| := by linarith
  have h4 : |u| ^ 4 = u ^ 4 :=
    (Even.pow_abs (by decide : Even 4) u).trans (by ring)
  rw [h4] at h
  have hpow : u ^ 4 / (1 - |u|) ≤ 2 * u ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (u ^ 2)]
  exact h.trans hpow

private lemma integrable_log_one_add_leakyReLUNormDev {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : α ≠ 0) :
    Integrable (fun Z : Fin d → ℝ ↦ Real.log (1 + leakyReLUNormDev d α Z))
      (stdGaussianVecMeasure d) := by
  have _ : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hμ_pos : 0 < leakyReLUSqMean α := leakyReLUSqMean_pos α
  have hlogS := (integrable_and_integral_log_sum_sq_genLeakyReLU (d := d) one_ne_zero hα).1
  have hae : ∀ᵐ Z ∂(stdGaussianVecMeasure d),
      Real.log (∑ i : Fin d, (genLeakyReLU 1 α (Z i)) ^ 2) -
        Real.log ((d : ℝ) * leakyReLUSqMean α) =
        Real.log (1 + leakyReLUNormDev d α Z) := by
    filter_upwards [ae_pos_sum_sq_genLeakyReLU (d := d) one_ne_zero hα] with Z hZ
    rw [one_add_leakyReLUNormDev hd α Z, leakyReLUSqSum_apply,
      Real.log_div (by simpa [leakyReLU_eq_genLeakyReLU] using hZ.ne') (mul_pos hd_pos hμ_pos).ne']
    simp
  exact (hlogS.sub (integrable_const _)).congr hae

private lemma integral_log_one_add_leakyReLUNormDev {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : α ≠ 0) :
    ∫ Z : Fin d → ℝ, Real.log (1 + leakyReLUNormDev d α Z) ∂(stdGaussianVecMeasure d) =
      2 * lyapunovIntegral d α - Real.log ((d : ℝ) * leakyReLUSqMean α) := by
  have _ : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hμ_pos : 0 < leakyReLUSqMean α := leakyReLUSqMean_pos α
  have hlogS := integrable_and_integral_log_sum_sq_genLeakyReLU (d := d) one_ne_zero hα
  have hae : ∀ᵐ Z ∂(stdGaussianVecMeasure d),
      Real.log (1 + leakyReLUNormDev d α Z) =
        Real.log (∑ i : Fin d, (genLeakyReLU 1 α (Z i)) ^ 2) -
          Real.log ((d : ℝ) * leakyReLUSqMean α) := by
    filter_upwards [ae_pos_sum_sq_genLeakyReLU (d := d) one_ne_zero hα] with Z hZ
    rw [one_add_leakyReLUNormDev hd α Z, leakyReLUSqSum_apply,
      Real.log_div (by simpa [leakyReLU_eq_genLeakyReLU] using hZ.ne') (mul_pos hd_pos hμ_pos).ne']
    simp
  rw [integral_congr_ae hae, integral_sub hlogS.1 (integrable_const _), hlogS.2,
    integral_const, ← lyapunovIntegral_def]
  simp

private lemma integrableOn_Ioi_log_sq_gaussianPDF :
    IntegrableOn (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (Real.log (x ^ 2)) ^ 2) (Ioi 0) volume := by
  have hmeas_int : AEStronglyMeasurable
      (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (Real.log (x ^ 2)) ^ 2) volume :=
    ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).mul
      (((continuous_id.pow 2).measurable.log).pow_const 2)).aestronglyMeasurable
  rw [(Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)).symm]
  refine IntegrableOn.union ?_ ?_
  · have hrpow : IntegrableOn (fun x : ℝ ↦ 64 * x ^ (-1 / 2 : ℝ)) (Ioc 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 64
    refine hrpow.mono' hmeas_int.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      abs_of_nonneg (sq_nonneg _)]
    have hpdf : gaussianPDFReal 0 1 x ≤ 1 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
      have h2 : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
      simpa using mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    have hlog_sq : (Real.log (x ^ 2)) ^ 2 ≤ 64 * x ^ (-1 / 2 : ℝ) := by
      have hlt := Real.abs_log_mul_self_rpow_lt x (1 / 4) hx0 hx1 (by norm_num)
      have hneg : |Real.log x| * x ^ (1 / 4 : ℝ) < 4 := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)] at hlt
        linarith
      have hsq : (Real.log x) ^ 2 * x ^ (1 / 2 : ℝ) ≤ 16 := by
        have h0 : 0 ≤ |Real.log x| * x ^ (1 / 4 : ℝ) := by positivity
        have hpow := pow_le_pow_left₀ h0 hneg.le 2
        rw [mul_pow, sq_abs, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2,
          ← Real.rpow_mul hx0.le] at hpow
        norm_num at hpow ⊢
        exact hpow
      have hpow_neg : x ^ (1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hx0]; norm_num
      rw [Real.log_pow, Nat.cast_ofNat, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      calc 4 * (Real.log x) ^ 2
          = 4 * ((Real.log x) ^ 2 * (x ^ (1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ))) := by
            rw [hpow_neg, mul_one]
        _ = 4 * (((Real.log x) ^ 2 * x ^ (1 / 2 : ℝ)) * x ^ (-1 / 2 : ℝ)) := by ring
        _ ≤ 4 * (16 * x ^ (-1 / 2 : ℝ)) := by gcongr
        _ = 64 * x ^ (-1 / 2 : ℝ) := by ring
    simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg hx0.le _))] using mul_le_mul hpdf hlog_sq (sq_nonneg _) zero_le_one
  · have hexp : IntegrableOn (fun x : ℝ ↦ (16 * Real.exp 1) * Real.exp (-x)) (Ioi 1) volume :=
      (integrableOn_exp_neg_Ioi 1).const_mul _
    refine hexp.mono' hmeas_int.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      abs_of_nonneg (sq_nonneg _)]
    have hlog_le : (Real.log (x ^ 2)) ^ 2 ≤ 4 * x ^ 2 := by
      rw [Real.log_pow, Nat.cast_ofNat, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hle := Real.log_le_self hx0.le
      have hnn : 0 ≤ Real.log x := Real.log_nonneg hx.le
      nlinarith [mul_self_le_mul_self hnn hle]
    have hpdf_le : gaussianPDFReal 0 1 x * x ^ 2 ≤ 4 * Real.exp 1 * Real.exp (-x) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
      have hx2' : x ^ 2 ≤ 4 * Real.exp (x ^ 2 / 4) := by
        have := Real.add_one_le_exp (x ^ 2 / 4)
        linarith
      have h2 : Real.exp (-(x ^ 2 / 2)) * x ^ 2 ≤ 4 * Real.exp 1 * Real.exp (-x) := by
        calc Real.exp (-(x ^ 2 / 2)) * x ^ 2
            ≤ Real.exp (-(x ^ 2 / 2)) * (4 * Real.exp (x ^ 2 / 4)) :=
              mul_le_mul_of_nonneg_left hx2' (Real.exp_pos _).le
          _ = 4 * Real.exp (-(x ^ 2 / 4)) := by
              rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ 4 * Real.exp (1 - x) := by
              gcongr
              nlinarith [sq_nonneg (x - 2)]
          _ = 4 * Real.exp 1 * Real.exp (-x) := by
              rw [sub_eq_add_neg, Real.exp_add]; ring
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) * x ^ 2
          = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(x ^ 2 / 2)) * x ^ 2) := by ring
        _ ≤ 1 * (4 * Real.exp 1 * Real.exp (-x)) :=
            mul_le_mul h1 h2 (mul_nonneg (Real.exp_pos _).le (sq_nonneg x)) zero_le_one
        _ = 4 * Real.exp 1 * Real.exp (-x) := one_mul _
    calc gaussianPDFReal 0 1 x * (Real.log (x ^ 2)) ^ 2
        ≤ gaussianPDFReal 0 1 x * (4 * x ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_le (gaussianPDFReal_nonneg _ _ _)
      _ = 4 * (gaussianPDFReal 0 1 x * x ^ 2) := by ring
      _ ≤ 4 * (4 * Real.exp 1 * Real.exp (-x)) := by gcongr
      _ = 16 * Real.exp 1 * Real.exp (-x) := by ring

private lemma memLp_two_log_sq_gaussianReal :
    MemLp (fun z : ℝ ↦ Real.log (z ^ 2)) 2 (gaussianReal 0 1) := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ Real.log (z ^ 2)) (gaussianReal 0 1) :=
    ((continuous_id.pow 2).measurable.log).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas,
    TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  let f : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 1 x * (Real.log (x ^ 2)) ^ 2
  change Integrable f volume
  have hf_pos : IntegrableOn f (Ioi 0) volume := integrableOn_Ioi_log_sq_gaussianPDF
  have hf_neg : IntegrableOn f (Iic 0) volume := by
    have hIio : IntegrableOn f (Iio 0) volume := by
      have hmap := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (f := f) (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))
      have heven : ∀ x : ℝ, f (-x) = f x := fun x ↦ by
        simp [f, TauCeti.Probability.gaussianPDFReal_zero_neg]
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
        ext x; simp
      rw [hpre] at hmap
      exact (hmap.mpr hf_pos).congr (Filter.Eventually.of_forall fun x ↦ heven x)
    have hIic : Iic (0 : ℝ) = Iio (0 : ℝ) ∪ {(0 : ℝ)} := Iio_union_right.symm
    have hzero : IntegrableOn f {(0 : ℝ)} volume := by
      rw [IntegrableOn, Measure.restrict_singleton, Real.volume_singleton, zero_smul]
      exact integrable_zero_measure
    rw [hIic]
    exact hIio.union hzero
  have hunion : Iic (0 : ℝ) ∪ Ioi (0 : ℝ) = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hf_neg.union hf_pos

private lemma abs_log_le_of_pos_le {lo x : ℝ} (hlo : 0 < lo) (hle : lo ≤ x) :
    |Real.log x| ≤ |Real.log lo| + |x - 1| := by
  by_cases hx1 : 1 ≤ x
  · rw [abs_of_nonneg (Real.log_nonneg hx1)]
    have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx1)
    exact h1.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  · push Not at hx1
    rw [abs_of_nonpos (Real.log_nonpos (hlo.trans_le hle).le hx1.le)]
    have h1 : Real.log lo ≤ Real.log x := Real.log_le_log hlo hle
    exact (neg_le_neg h1).trans ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _)))

private lemma ae_abs_log_one_add_leakyReLUNormDev_le {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : α ≠ 0) :
    ∀ᵐ Z ∂(stdGaussianVecMeasure d),
      |Real.log (1 + leakyReLUNormDev d α Z)| ≤
        |Real.log ((min 1 (α ^ 2)) / ((d : ℝ) * leakyReLUSqMean α))| +
          |Real.log ((Z ⟨0, by omega⟩) ^ 2)| + |leakyReLUNormDev d α Z| := by
  let i0 : Fin d := ⟨0, by omega⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hμ_pos : 0 < leakyReLUSqMean α := leakyReLUSqMean_pos α
  let c : ℝ := min 1 (α ^ 2)
  have hc_pos : 0 < c := lt_min zero_lt_one (sq_pos_of_ne_zero hα)
  have hae_z0 : ∀ᵐ Z ∂(stdGaussianVecMeasure d), Z i0 ≠ 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i0
    have hnull : (stdGaussianVecMeasure d) {Z : Fin d → ℝ | Z i0 = 0} = 0 := by
      have hset : {Z : Fin d → ℝ | Z i0 = 0} = (fun Z : Fin d → ℝ ↦ Z i0) ⁻¹' {(0 : ℝ)} := rfl
      rw [stdGaussianVecMeasure_def, hset,
        hmp.measure_preimage (measurableSet_singleton (0 : ℝ)).nullMeasurableSet]
      have _ : NullSingletonClass (gaussianReal 0 1) :=
        nullSingletonClass_gaussianReal one_ne_zero
      exact @measure_singleton ℝ _ (gaussianReal 0 1) _ 0
    exact ae_iff.mpr (by simpa using hnull)
  filter_upwards [hae_z0] with Z hZ0
  have hZ0_sq : 0 < (Z i0) ^ 2 := sq_pos_of_ne_zero hZ0
  have hS_lo : c * (Z i0) ^ 2 ≤ leakyReLUSqSum d α Z := by
    have hcoord : c * (Z i0) ^ 2 ≤ (leakyReLU α (Z i0)) ^ 2 := by
      rw [leakyReLU_eq_genLeakyReLU]
      rcases sq_genLeakyReLU_eq_or 1 α (Z i0) with h | h <;> rw [h]
      · exact mul_le_mul_of_nonneg_right (by simp [c]) (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (α ^ 2)) (sq_nonneg _)
    rw [leakyReLUSqSum_apply]
    exact hcoord.trans
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (leakyReLU α (Z i))) (Finset.mem_univ i0))
  have hratio_lo : (c / ((d : ℝ) * leakyReLUSqMean α)) * (Z i0) ^ 2 ≤
      1 + leakyReLUNormDev d α Z := by
    rw [one_add_leakyReLUNormDev hd α Z, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hS_lo (mul_pos hd_pos hμ_pos).le
  have hlo_pos : 0 < (c / ((d : ℝ) * leakyReLUSqMean α)) * (Z i0) ^ 2 :=
    mul_pos (div_pos hc_pos (mul_pos hd_pos hμ_pos)) hZ0_sq
  have hlog_bnd := abs_log_le_of_pos_le hlo_pos hratio_lo
  rw [Real.log_mul (div_pos hc_pos (mul_pos hd_pos hμ_pos)).ne' hZ0_sq.ne',
    add_sub_cancel_left] at hlog_bnd
  exact hlog_bnd.trans (add_le_add_left (abs_add_le _ _) _)

private lemma memLp_and_integral_sq_log_one_add_leakyReLUNormDev
    {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : α ≠ 0) :
    MemLp (fun Z : Fin d → ℝ ↦ Real.log (1 + leakyReLUNormDev d α Z)) 2
      (stdGaussianVecMeasure d) ∧
    ∫ Z : Fin d → ℝ, (Real.log (1 + leakyReLUNormDev d α Z)) ^ 2 ∂(stdGaussianVecMeasure d) ≤
      3 * ((Real.log ((min 1 (α ^ 2)) / ((d : ℝ) * leakyReLUSqMean α))) ^ 2 +
        (∫ z : ℝ, (Real.log (z ^ 2)) ^ 2 ∂(gaussianReal 0 1)) +
        asymptoticConst α / (d : ℝ)) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let P := stdGaussianVecMeasure d
  let a : ℝ := Real.log ((min 1 (α ^ 2)) / ((d : ℝ) * leakyReLUSqMean α))
  let G : (Fin d → ℝ) → ℝ := fun Z ↦
    3 * (a ^ 2 + (Real.log ((Z i0) ^ 2)) ^ 2 + (leakyReLUNormDev d α Z) ^ 2)
  have hint_z0 : Integrable (fun Z : Fin d → ℝ ↦ (Real.log ((Z i0) ^ 2)) ^ 2) P := by
    have h1d : Integrable (fun z : ℝ ↦ (Real.log (z ^ 2)) ^ 2) (gaussianReal 0 1) :=
      (memLp_two_iff_integrable_sq
        ((continuous_id.pow 2).measurable.log).aestronglyMeasurable).mp
        memLp_two_log_sq_gaussianReal
    change Integrable (fun Z : Fin d → ℝ ↦ (Real.log ((Z i0) ^ 2)) ^ 2) (stdGaussianVecMeasure d)
    rw [stdGaussianVecMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1)
      i0).integrable_comp_of_integrable h1d
  have hint_dev : Integrable (fun Z : Fin d → ℝ ↦ (leakyReLUNormDev d α Z) ^ 2) P :=
    integrable_pow_leakyReLUNormDev d α 2
  have hint_G : Integrable G P :=
    (((integrable_const (a ^ 2)).add hint_z0).add hint_dev).const_mul 3
  have hae_sq : ∀ᵐ Z ∂P, (Real.log (1 + leakyReLUNormDev d α Z)) ^ 2 ≤ G Z := by
    filter_upwards [ae_abs_log_one_add_leakyReLUNormDev_le hd hα] with Z hZ
    have hsq3 : (|a| + |Real.log ((Z i0) ^ 2)| + |leakyReLUNormDev d α Z|) ^ 2 ≤
        3 * (|a| ^ 2 + |Real.log ((Z i0) ^ 2)| ^ 2 + |leakyReLUNormDev d α Z| ^ 2) := by
      nlinarith [sq_nonneg (|a| - |Real.log ((Z i0) ^ 2)|),
        sq_nonneg (|Real.log ((Z i0) ^ 2)| - |leakyReLUNormDev d α Z|),
        sq_nonneg (|leakyReLUNormDev d α Z| - |a|)]
    calc (Real.log (1 + leakyReLUNormDev d α Z)) ^ 2
        = |Real.log (1 + leakyReLUNormDev d α Z)| ^ 2 := (sq_abs _).symm
      _ ≤ (|a| + |Real.log ((Z i0) ^ 2)| + |leakyReLUNormDev d α Z|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hZ 2
      _ ≤ 3 * (|a| ^ 2 + |Real.log ((Z i0) ^ 2)| ^ 2 + |leakyReLUNormDev d α Z| ^ 2) := hsq3
      _ = G Z := by simp only [G, sq_abs]
  have hmeas : AEStronglyMeasurable (fun Z : Fin d → ℝ ↦ Real.log (1 + leakyReLUNormDev d α Z)) P :=
    ((measurable_const.add (measurable_leakyReLUNormDev d α)).log).aestronglyMeasurable
  have hint_sq : Integrable (fun Z : Fin d →
    ℝ ↦ (Real.log (1 + leakyReLUNormDev d α Z)) ^ 2) P := by
    refine hint_G.mono' (hmeas.pow 2) ?_
    filter_upwards [hae_sq] with Z hZ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hZ
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hint_sq, ?_⟩
  have hmono : ∫ Z : Fin d → ℝ, (Real.log (1 + leakyReLUNormDev d α Z)) ^ 2 ∂P ≤
      ∫ Z : Fin d → ℝ, G Z ∂P :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_G hae_sq
  have hG_eq : ∫ Z : Fin d → ℝ, G Z ∂P =
      3 * (a ^ 2 + (∫ z : ℝ, (Real.log (z ^ 2)) ^ 2 ∂(gaussianReal 0 1)) +
        asymptoticConst α / (d : ℝ)) := by
    have hz0_eq : ∫ Z : Fin d → ℝ, (Real.log ((Z i0) ^ 2)) ^ 2 ∂P =
        ∫ z : ℝ, (Real.log (z ^ 2)) ^ 2 ∂(gaussianReal 0 1) := by
      have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i0
      have h1d : Integrable (fun z : ℝ ↦ (Real.log (z ^ 2)) ^ 2) (gaussianReal 0 1) :=
        (memLp_two_iff_integrable_sq
          ((continuous_id.pow 2).measurable.log).aestronglyMeasurable).mp
          memLp_two_log_sq_gaussianReal
      have hmeas' : AEStronglyMeasurable (fun z : ℝ ↦ (Real.log (z ^ 2)) ^ 2)
          (Measure.map (Function.eval i0) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) := by
        rw [hmp.map_eq]; exact h1d.aestronglyMeasurable
      change ∫ Z : Fin d → ℝ, (Real.log ((Z i0) ^ 2)) ^ 2 ∂(stdGaussianVecMeasure d) = _
      rw [stdGaussianVecMeasure_def, ← integral_map hmp.aemeasurable hmeas', hmp.map_eq]
    have hsplit1 : ∫ Z : Fin d → ℝ, (a ^ 2 + Real.log ((Z i0) ^ 2) ^ 2) +
        (leakyReLUNormDev d α Z) ^ 2 ∂P =
        (∫ Z : Fin d → ℝ, a ^ 2 + Real.log ((Z i0) ^ 2) ^ 2 ∂P) +
        ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 2 ∂P :=
      integral_add ((integrable_const (a ^ 2)).add hint_z0) hint_dev
    have hsplit2 : ∫ Z : Fin d → ℝ, a ^ 2 + Real.log ((Z i0) ^ 2) ^ 2 ∂P =
        (∫ _ : Fin d → ℝ, a ^ 2 ∂P) + ∫ Z : Fin d → ℝ, Real.log ((Z i0) ^ 2) ^ 2 ∂P :=
      integral_add (integrable_const (a ^ 2)) hint_z0
    have hG_rew : (fun Z : Fin d → ℝ ↦ G Z) =
        fun Z ↦ 3 * ((a ^ 2 + Real.log ((Z i0) ^ 2) ^ 2) + (leakyReLUNormDev d α Z) ^ 2) := by
      ext Z; simp only [G, add_assoc]
    rw [hG_rew, integral_const_mul, hsplit1, hsplit2, integral_const, hz0_eq,
      integral_leakyReLUNormDev_two hd α]
    simp [P]
  exact hmono.trans_eq hG_eq

private lemma integral_sq_log_one_add_le_const_mul_sq {α : ℝ} (hα : α ≠ 0) :
    ∃ K ≥ 0, ∀ d : ℕ, 1 ≤ d →
      ∫ Z : Fin d → ℝ, (Real.log (1 + leakyReLUNormDev d α Z)) ^ 2 ∂(stdGaussianVecMeasure d) ≤
        K * (d : ℝ) ^ 2 := by
  let c : ℝ := min 1 (α ^ 2)
  have hc_pos : 0 < c := lt_min zero_lt_one (sq_pos_of_ne_zero hα)
  have hμ_pos : 0 < leakyReLUSqMean α := leakyReLUSqMean_pos α
  let M₀ : ℝ := ∫ z : ℝ, (Real.log (z ^ 2)) ^ 2 ∂(gaussianReal 0 1)
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let K : ℝ := 3 * (2 * (Real.log (c / leakyReLUSqMean α)) ^ 2 + 2 + M₀ + asymptoticConst α)
  have hK_nn : 0 ≤ K := by positivity [asymptoticConst_pos α]
  refine ⟨K, hK_nn, fun d hd ↦ ?_⟩
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := zero_lt_one.trans_le hd_ge1
  have hd_sq_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hlog_eq : Real.log (c / ((d : ℝ) * leakyReLUSqMean α)) =
      Real.log (c / leakyReLUSqMean α) - Real.log (d : ℝ) := by
    rw [show c / ((d : ℝ) * leakyReLUSqMean α) = (c / leakyReLUSqMean α) / (d : ℝ) by ring,
      Real.log_div (div_pos hc_pos hμ_pos).ne' hd_pos.ne']
  have hlog_sq : (Real.log (c / ((d : ℝ) * leakyReLUSqMean α))) ^ 2 ≤
      2 * (Real.log (c / leakyReLUSqMean α)) ^ 2 + 2 * (d : ℝ) ^ 2 := by
    rw [hlog_eq]
    have h1 : (Real.log (c / leakyReLUSqMean α) - Real.log (d : ℝ)) ^ 2 ≤
        2 * (Real.log (c / leakyReLUSqMean α)) ^ 2 + 2 * (Real.log (d : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log (c / leakyReLUSqMean α) + Real.log (d : ℝ))]
    have h2 : (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 := by
      have hnn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_ge1
      have hle : Real.log (d : ℝ) ≤ d := Real.log_le_self hd_pos.le
      exact pow_le_pow_left₀ hnn hle 2
    linarith
  have hasymp_le : asymptoticConst α / (d : ℝ) ≤ asymptoticConst α :=
    div_le_self (asymptoticConst_pos α).le hd_ge1
  have hbase := (memLp_and_integral_sq_log_one_add_leakyReLUNormDev hd hα).2
  have hL_le : (Real.log (c / leakyReLUSqMean α)) ^ 2 ≤
      (Real.log (c / leakyReLUSqMean α)) ^ 2 * (d : ℝ) ^ 2 :=
    le_mul_of_one_le_right (sq_nonneg _) hd_sq_ge1
  have hM_le : M₀ ≤ M₀ * (d : ℝ) ^ 2 := le_mul_of_one_le_right hM₀_nn hd_sq_ge1
  have hA_le : asymptoticConst α ≤ asymptoticConst α * (d : ℝ) ^ 2 :=
    le_mul_of_one_le_right (asymptoticConst_pos α).le hd_sq_ge1
  calc ∫ Z : Fin d → ℝ, (Real.log (1 + leakyReLUNormDev d α Z)) ^ 2 ∂(stdGaussianVecMeasure d)
      ≤ 3 * ((Real.log (c / ((d : ℝ) * leakyReLUSqMean α))) ^ 2 + M₀ +
          asymptoticConst α / (d : ℝ)) := hbase
    _ ≤ 3 * ((2 * (Real.log (c / leakyReLUSqMean α)) ^ 2 + 2 * (d : ℝ) ^ 2) + M₀ +
          asymptoticConst α) := by gcongr
    _ ≤ 3 * ((2 * ((Real.log (c / leakyReLUSqMean α)) ^ 2 * (d : ℝ) ^ 2) + 2 * (d : ℝ) ^ 2) +
          M₀ * (d : ℝ) ^ 2 + asymptoticConst α * (d : ℝ) ^ 2) := by gcongr
    _ = K * (d : ℝ) ^ 2 := by simp [K]; ring

private lemma integral_abs_log_mul_indicator_isBigO {α : ℝ} (hα : α ≠ 0) :
    (fun d : ℕ ↦ ∫ Z : Fin d → ℝ,
      |Real.log (1 + leakyReLUNormDev d α Z)| *
        ({Z : Fin d → ℝ | 1 / 2 < |leakyReLUNormDev d α Z|}).indicator 1 Z
      ∂(stdGaussianVecMeasure d)) =O[atTop] (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, htail⟩ :=
    chiSqDiff_tail_bound hα (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨K, hK, hL2⟩ := integral_sq_log_one_add_le_const_mul_sq hα
  have htend : Tendsto (fun d : ℕ ↦
      ((C₂ / 2) * (d : ℝ)) ^ 3 * Real.exp (-((C₂ / 2) * (d : ℝ)))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hC₂))
  have hev_le : ∀ᶠ d : ℕ in atTop,
      ((C₂ / 2) * (d : ℝ)) ^ 3 * Real.exp (-((C₂ / 2) * (d : ℝ))) ≤ 1 :=
    (htend.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_le
  let M : ℝ := (K ^ (1 / 2 : ℝ) * C₁ ^ (1 / 2 : ℝ)) * (2 / C₂) ^ 3
  refine Asymptotics.isBigO_iff.mpr ⟨M, eventually_atTop.mpr ⟨max N 1, fun d hd ↦ ?_⟩⟩
  have hd1 : 1 ≤ d := (le_max_right N 1).trans hd
  have hdN : N ≤ d := (le_max_left N 1).trans hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let P := stdGaussianVecMeasure d
  let E : Set (Fin d → ℝ) := {Z : Fin d → ℝ | 1 / 2 < |leakyReLUNormDev d α Z|}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_leakyReLUNormDev d α).norm
  have hf_mem : MemLp (fun Z : Fin d → ℝ ↦ |Real.log (1 + leakyReLUNormDev d α Z)|)
      (ENNReal.ofReal 2) P := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_and_integral_sq_log_one_add_leakyReLUNormDev hd1 hα).1.abs
  have hg_mem : MemLp (E.indicator (1 : (Fin d → ℝ) → ℝ)) (ENNReal.ofReal 2) P := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact memLp_indicator_const 2 hE_meas.nullMeasurableSet 1 (Or.inr (measure_ne_top P E))
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall fun Z ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) Z)
    hf_mem hg_mem
  have h1_bound : (∫ Z : Fin d → ℝ, |Real.log (1 + leakyReLUNormDev d α Z)| ^ (2 : ℝ) ∂P) ^
      (1 / 2 : ℝ) ≤ K ^ (1 / 2 : ℝ) * (d : ℝ) := by
    have hsq_eq : (∫ Z : Fin d → ℝ, |Real.log (1 + leakyReLUNormDev d α Z)| ^ (2 : ℝ) ∂P) =
        ∫ Z : Fin d → ℝ, (Real.log (1 + leakyReLUNormDev d α Z)) ^ 2 ∂P := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun Z ↦ ?_)
      dsimp only
      rw [Real.rpow_two, sq_abs]
    rw [hsq_eq]
    have hle : (∫ Z : Fin d → ℝ, (Real.log (1 + leakyReLUNormDev d α Z)) ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
        (K * (d : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) (hL2 d hd1) (by norm_num)
    have hrhs : (K * (d : ℝ) ^ 2) ^ (1 / 2 : ℝ) = K ^ (1 / 2 : ℝ) * (d : ℝ) := by
      rw [Real.mul_rpow hK (sq_nonneg _), ← Real.rpow_natCast (d : ℝ) 2,
        ← Real.rpow_mul hd_pos.le]
      norm_num
    exact hle.trans_eq hrhs
  have h2_bound : (∫ Z : Fin d → ℝ, (E.indicator (1 : (Fin d → ℝ) → ℝ) Z) ^ (2 : ℝ) ∂P) ^
      (1 / 2 : ℝ) ≤ C₁ ^ (1 / 2 : ℝ) * Real.exp (-(C₂ / 2) * (d : ℝ)) := by
    have hind_eq : (∫ Z : Fin d → ℝ, (E.indicator (1 : (Fin d → ℝ) → ℝ) Z) ^ (2 : ℝ) ∂P) =
        P.real E := by
      have hrew : (fun Z : Fin d → ℝ ↦ (E.indicator (1 : (Fin d → ℝ) → ℝ) Z) ^ (2 : ℝ)) =
          E.indicator (1 : (Fin d → ℝ) → ℝ) := by
        ext Z
        by_cases hZ : Z ∈ E <;> simp [hZ]
      rw [hrew, integral_indicator_one hE_meas]
    rw [hind_eq]
    have hle : (P.real E) ^ (1 / 2 : ℝ) ≤ (C₁ * Real.exp (-C₂ * (d : ℝ))) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow measureReal_nonneg (htail d hd1) (by norm_num)
    have hrhs : (C₁ * Real.exp (-C₂ * (d : ℝ))) ^ (1 / 2 : ℝ) =
        C₁ ^ (1 / 2 : ℝ) * Real.exp (-(C₂ / 2) * (d : ℝ)) := by
      rw [Real.mul_rpow hC₁.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    exact hle.trans_eq hrhs
  have hcs' : ∫ Z : Fin d → ℝ,
      |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z ∂P ≤
      (K ^ (1 / 2 : ℝ) * C₁ ^ (1 / 2 : ℝ)) * ((d : ℝ) * Real.exp (-(C₂ / 2) * (d : ℝ))) := by
    have h1_nn : 0 ≤ (∫ Z : Fin d → ℝ, |Real.log (1 + leakyReLUNormDev d α Z)| ^ (2 : ℝ) ∂P) ^
        (1 / 2 : ℝ) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    have h2_nn : 0 ≤ (∫ Z : Fin d → ℝ, (E.indicator (1 : (Fin d → ℝ) → ℝ) Z) ^ (2 : ℝ) ∂P) ^
        (1 / 2 : ℝ) :=
      Real.rpow_nonneg (integral_nonneg fun Z ↦ Real.rpow_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) Z) _) _
    calc ∫ Z : Fin d → ℝ, |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z ∂P
        ≤ (∫ Z : Fin d → ℝ, |Real.log (1 + leakyReLUNormDev d α Z)| ^ (2 : ℝ) ∂P) ^
            (1 / 2 : ℝ) *
          (∫ Z : Fin d → ℝ, (E.indicator (1 : (Fin d → ℝ) → ℝ) Z) ^ (2 : ℝ) ∂P) ^
            (1 / 2 : ℝ) := hcs
      _ ≤ (K ^ (1 / 2 : ℝ) * (d : ℝ)) *
          (C₁ ^ (1 / 2 : ℝ) * Real.exp (-(C₂ / 2) * (d : ℝ))) :=
          mul_le_mul h1_bound h2_bound h2_nn (mul_nonneg (Real.rpow_nonneg hK _) hd_pos.le)
      _ = (K ^ (1 / 2 : ℝ) * C₁ ^ (1 / 2 : ℝ)) * ((d : ℝ) * Real.exp (-(C₂ / 2) * (d : ℝ))) := by
          ring
  have hexp_d : (d : ℝ) * Real.exp (-(C₂ / 2) * (d : ℝ)) ≤
      (2 / C₂) ^ 3 * ((d : ℝ) ^ 2)⁻¹ := by
    have hpoly := hN d hdN
    have hmul : (d : ℝ) * Real.exp (-(C₂ / 2) * (d : ℝ)) =
        ((2 / C₂) ^ 3 * ((d : ℝ) ^ 2)⁻¹) *
          (((C₂ / 2) * (d : ℝ)) ^ 3 * Real.exp (-((C₂ / 2) * (d : ℝ)))) := by
      have hc2 : C₂ ≠ 0 := hC₂.ne'
      have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
      have hexp_eq : Real.exp (-(C₂ / 2) * (d : ℝ)) = Real.exp (-((C₂ / 2) * (d : ℝ))) := by
        ring_nf
      rw [hexp_eq]
      field_simp [hc2, hd0]
    rw [hmul]
    exact mul_le_of_le_one_right (by positivity) hpoly
  have hint_nn : 0 ≤ ∫ Z : Fin d →
    ℝ, |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z ∂P :=
    integral_nonneg fun Z ↦ mul_nonneg (abs_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) Z)
  rw [Real.norm_eq_abs, abs_of_nonneg hint_nn, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd_pos))]
  calc ∫ Z : Fin d → ℝ, |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z ∂P
      ≤ (K ^ (1 / 2 : ℝ) * C₁ ^ (1 / 2 : ℝ)) * ((d : ℝ) * Real.exp (-(C₂ / 2) * (d : ℝ))) := hcs'
    _ ≤ (K ^ (1 / 2 : ℝ) * C₁ ^ (1 / 2 : ℝ)) * ((2 / C₂) ^ 3 * ((d : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hexp_d (by positivity)
    _ = M * ((d : ℝ) ^ 2)⁻¹ := by simp [M]; ring

private lemma integral_log_one_add_sub_quadratic_isBigO {α : ℝ} (hα : α ≠ 0) :
    (fun d : ℕ ↦ (∫ Z : Fin d →
      ℝ, Real.log (1 + leakyReLUNormDev d α Z) ∂(stdGaussianVecMeasure d)) +
      asymptoticConst α / (2 * (d : ℝ))) =O[atTop] (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹) := by
  have hrem_isBigO : (fun d : ℕ ↦ ∫ Z : Fin d → ℝ,
      (Real.log (1 + leakyReLUNormDev d α Z) -
        (leakyReLUNormDev d α Z - (leakyReLUNormDev d α Z) ^ 2 / 2 +
          (leakyReLUNormDev d α Z) ^ 3 / 3)) ∂(stdGaussianVecMeasure d)) =O[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹) := by
    have h4 : (fun d : ℕ ↦ 13 * ∫ Z : Fin d → ℝ,
        (leakyReLUNormDev d α Z) ^ 4 ∂(stdGaussianVecMeasure d)) =O[atTop]
        (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹) :=
      (integral_leakyReLUNormDev_four_isBigO α).const_mul_left 13
    have htail := integral_abs_log_mul_indicator_isBigO hα
    obtain ⟨M₁, hM₁⟩ := h4.bound
    obtain ⟨M₂, hM₂⟩ := htail.bound
    refine Asymptotics.isBigO_iff.mpr ⟨M₁ + M₂, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hM₁, hM₂] with d hd1 h1 h2
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    let P := stdGaussianVecMeasure d
    let E : Set (Fin d → ℝ) := {Z : Fin d → ℝ | 1 / 2 < |leakyReLUNormDev d α Z|}
    have hE_meas : MeasurableSet E :=
      measurableSet_lt measurable_const (measurable_leakyReLUNormDev d α).norm
    let R : (Fin d → ℝ) → ℝ := fun Z ↦
      Real.log (1 + leakyReLUNormDev d α Z) -
        (leakyReLUNormDev d α Z - (leakyReLUNormDev d α Z) ^ 2 / 2 +
          (leakyReLUNormDev d α Z) ^ 3 / 3)
    have hf_mem : MemLp (fun Z : Fin d → ℝ ↦ |Real.log (1 + leakyReLUNormDev d α Z)|) 2 P :=
      (memLp_and_integral_sq_log_one_add_leakyReLUNormDev hd1 hα).1.abs
    have hg_mem : MemLp (E.indicator (1 : (Fin d → ℝ) → ℝ)) 2 P :=
      memLp_indicator_const 2 hE_meas.nullMeasurableSet 1 (Or.inr (measure_ne_top P E))
    have hint_tail : Integrable (fun Z : Fin d → ℝ ↦
        |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z) P :=
      hf_mem.integrable_mul hg_mem
    have hint_maj : Integrable (fun Z : Fin d → ℝ ↦
        13 * (leakyReLUNormDev d α Z) ^ 4 +
          |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z) P :=
      ((integrable_pow_leakyReLUNormDev d α 4).const_mul 13).add hint_tail
    have hpw : ∀ Z : Fin d → ℝ, |R Z| ≤
        13 * (leakyReLUNormDev d α Z) ^ 4 +
          |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z := by
      intro Z
      let u : ℝ := leakyReLUNormDev d α Z
      have hu4_eq : |u| ^ 4 = u ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      have hu4 : 0 ≤ u ^ 4 := hu4_eq ▸ pow_nonneg (abs_nonneg _) 4
      by_cases hZ : Z ∈ E
      · have hu_gt : 1 / 2 < |u| := hZ
        have h2u : 1 ≤ 2 * |u| := by linarith
        have hu1 : |u| ≤ 8 * u ^ 4 := by
          have hpow : 1 ≤ (2 * |u|) ^ 3 := one_le_pow₀ h2u
          calc |u| = 1 * |u| := (one_mul _).symm
            _ ≤ (2 * |u|) ^ 3 * |u| := mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
            _ = 8 * |u| ^ 4 := by ring
            _ = 8 * u ^ 4 := by rw [hu4_eq]
        have hu2 : |u| ^ 2 / 2 ≤ 2 * u ^ 4 := by
          have hpow : 1 ≤ (2 * |u|) ^ 2 := one_le_pow₀ h2u
          calc |u| ^ 2 / 2 = (1 * |u| ^ 2) / 2 := by rw [one_mul]
            _ ≤ ((2 * |u|) ^ 2 * |u| ^ 2) / 2 := by gcongr
            _ = 2 * |u| ^ 4 := by ring
            _ = 2 * u ^ 4 := by rw [hu4_eq]
        have hu3 : |u| ^ 3 / 3 ≤ u ^ 4 := by
          calc |u| ^ 3 / 3 = (1 * |u| ^ 3) / 3 := by rw [one_mul]
            _ ≤ ((2 * |u|) * |u| ^ 3) / 3 := by gcongr
            _ = (2 / 3) * |u| ^ 4 := by ring
            _ ≤ 1 * |u| ^ 4 := by gcongr; norm_num
            _ = u ^ 4 := by rw [one_mul, hu4_eq]
        have hQ : |u - u ^ 2 / 2 + u ^ 3 / 3| ≤ 11 * u ^ 4 := by
          have h12 : |u - u ^ 2 / 2| ≤ |u| + |u ^ 2 / 2| := abs_sub _ _
          have hdiv2 : |u ^ 2 / 2| = |u| ^ 2 / 2 := by
            rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hdiv3 : |u ^ 3 / 3| = |u| ^ 3 / 3 := by
            rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          calc |u - u ^ 2 / 2 + u ^ 3 / 3|
              ≤ |u - u ^ 2 / 2| + |u ^ 3 / 3| := abs_add_le _ _
            _ ≤ (|u| + |u ^ 2 / 2|) + |u ^ 3 / 3| := add_le_add_left h12 _
            _ = |u| + |u| ^ 2 / 2 + |u| ^ 3 / 3 := by rw [hdiv2, hdiv3]
            _ ≤ 8 * u ^ 4 + 2 * u ^ 4 + u ^ 4 := add_le_add (add_le_add hu1 hu2) hu3
            _ = 11 * u ^ 4 := by ring
        have hind1 : E.indicator (1 : (Fin d → ℝ) → ℝ) Z = 1 := Set.indicator_of_mem hZ 1
        calc |R Z|
            = |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)| := rfl
          _ ≤ |Real.log (1 + u)| + |u - u ^ 2 / 2 + u ^ 3 / 3| := abs_sub _ _
          _ ≤ |Real.log (1 + u)| + 11 * u ^ 4 := add_le_add_right hQ _
          _ ≤ 13 * u ^ 4 + |Real.log (1 + u)| * E.indicator 1 Z := by
              rw [hind1, mul_one]; linarith
      · have hu_le : |u| ≤ 1 / 2 := not_lt.mp hZ
        have hind_nn : 0 ≤ |Real.log (1 + u)| * E.indicator (1 : (Fin d → ℝ) → ℝ) Z :=
          mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) Z)
        calc |R Z|
            = |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)| := rfl
          _ ≤ 2 * u ^ 4 := abs_log_one_add_sub_cubic_le hu_le
          _ ≤ 13 * u ^ 4 + |Real.log (1 + u)| * E.indicator 1 Z := by linarith
    have hint_R : Integrable R P :=
      hint_maj.mono'
        (((measurable_const.add (measurable_leakyReLUNormDev d α)).log).sub
          (((measurable_leakyReLUNormDev d α).sub
            ((measurable_leakyReLUNormDev d α).pow_const 2 |>.div_const 2)).add
            ((measurable_leakyReLUNormDev d α).pow_const 3 |>.div_const 3))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun Z ↦ by
          rw [Real.norm_eq_abs]; exact hpw Z)
    have hnorm_le : ‖∫ Z : Fin d → ℝ, R Z ∂P‖ ≤
        ‖13 * ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 4 ∂P‖ +
          ‖∫ Z : Fin d → ℝ, |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z ∂P‖ := by
      have h1 : ‖∫ Z : Fin d → ℝ, R Z ∂P‖ ≤ ∫ Z : Fin d → ℝ, ‖R Z‖ ∂P :=
        norm_integral_le_integral_norm R
      have h2 : ∫ Z : Fin d → ℝ, ‖R Z‖ ∂P ≤ ∫ Z : Fin d → ℝ,
          (13 * (leakyReLUNormDev d α Z) ^ 4 +
            |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z) ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_maj
          (Filter.Eventually.of_forall fun Z ↦ by
            change ‖R Z‖ ≤ _
            rw [Real.norm_eq_abs]
            exact hpw Z)
      have h3 : ∫ Z : Fin d → ℝ,
          (13 * (leakyReLUNormDev d α Z) ^ 4 +
            |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z) ∂P =
          13 * ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 4 ∂P +
            ∫ Z : Fin d → ℝ, |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z ∂P := by
        rw [integral_add ((integrable_pow_leakyReLUNormDev d α 4).const_mul 13) hint_tail,
          integral_const_mul]
      have h4_nn : 0 ≤ 13 * ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 4 ∂P := by
        refine mul_nonneg (by norm_num) (integral_nonneg fun Z ↦ ?_)
        have : (leakyReLUNormDev d α Z) ^ 4 = ((leakyReLUNormDev d α Z) ^ 2) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
      have htail_nn : 0 ≤ ∫ Z : Fin d → ℝ,
          |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z ∂P :=
        integral_nonneg fun Z ↦
          mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) Z)
      calc ‖∫ Z : Fin d → ℝ, R Z ∂P‖
          ≤ ∫ Z : Fin d → ℝ, ‖R Z‖ ∂P := h1
        _ ≤ 13 * ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 4 ∂P +
              ∫ Z : Fin d → ℝ, |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z ∂P :=
            h2.trans_eq h3
        _ = ‖13 * ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 4 ∂P‖ +
              ‖∫ Z : Fin d → ℝ, |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z ∂P‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg h4_nn, Real.norm_eq_abs, abs_of_nonneg htail_nn]
    calc ‖∫ Z : Fin d → ℝ, R Z ∂P‖
        ≤ ‖13 * ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 4 ∂P‖ +
            ‖∫ Z : Fin d → ℝ, |Real.log (1 + leakyReLUNormDev d α Z)| * E.indicator 1 Z ∂P‖ :=
          hnorm_le
      _ ≤ M₁ * ‖((d : ℝ) ^ 2)⁻¹‖ + M₂ * ‖((d : ℝ) ^ 2)⁻¹‖ := add_le_add h1 h2
      _ = (M₁ + M₂) * ‖((d : ℝ) ^ 2)⁻¹‖ := by ring
  have hcubic : (fun d : ℕ ↦ (1 / 3 : ℝ) *
      ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 3 ∂(stdGaussianVecMeasure d)) =O[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹) :=
    (integral_leakyReLUNormDev_three_isBigO α).const_mul_left (1 / 3)
  have hsum_bigO := hrem_isBigO.add hcubic
  refine hsum_bigO.congr' (eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩) EventuallyEq.rfl
  let P := stdGaussianVecMeasure d
  have hint_log : Integrable (fun Z : Fin d → ℝ ↦ Real.log (1 + leakyReLUNormDev d α Z)) P :=
    integrable_log_one_add_leakyReLUNormDev hd hα
  have hint1 : Integrable (fun Z : Fin d → ℝ ↦ leakyReLUNormDev d α Z) P := by
    simpa using integrable_pow_leakyReLUNormDev d α 1
  have hint2 : Integrable (fun Z : Fin d → ℝ ↦ (leakyReLUNormDev d α Z) ^ 2 / 2) P := by
    simpa [div_eq_inv_mul] using (integrable_pow_leakyReLUNormDev d α 2).const_mul (2⁻¹ : ℝ)
  have hint3 : Integrable (fun Z : Fin d → ℝ ↦ (leakyReLUNormDev d α Z) ^ 3 / 3) P := by
    simpa [div_eq_inv_mul] using (integrable_pow_leakyReLUNormDev d α 3).const_mul (3⁻¹ : ℝ)
  have hintQ : Integrable (fun Z : Fin d → ℝ ↦
      (leakyReLUNormDev d α Z - (leakyReLUNormDev d α Z) ^ 2 / 2) +
        (leakyReLUNormDev d α Z) ^ 3 / 3) P :=
    (hint1.sub hint2).add hint3
  have hQ_eq : ∫ Z : Fin d → ℝ,
      ((leakyReLUNormDev d α Z - (leakyReLUNormDev d α Z) ^ 2 / 2) +
        (leakyReLUNormDev d α Z) ^ 3 / 3) ∂P =
      -asymptoticConst α / (2 * (d : ℝ)) +
        (1 / 3 : ℝ) * ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 3 ∂P := by
    have hsplit1 : ∫ Z : Fin d → ℝ,
        (leakyReLUNormDev d α Z - (leakyReLUNormDev d α Z) ^ 2 / 2) +
          (leakyReLUNormDev d α Z) ^ 3 / 3 ∂P =
        (∫ Z : Fin d → ℝ, leakyReLUNormDev d α Z - (leakyReLUNormDev d α Z) ^ 2 / 2 ∂P) +
          ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 3 / 3 ∂P :=
      integral_add (hint1.sub hint2) hint3
    have hsplit2 : ∫ Z : Fin d → ℝ, leakyReLUNormDev d α Z - (leakyReLUNormDev d α Z) ^ 2 / 2 ∂P =
        (∫ Z : Fin d → ℝ, leakyReLUNormDev d α Z ∂P) -
          ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 2 / 2 ∂P :=
      integral_sub hint1 hint2
    have h2 : ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 2 / 2 ∂P =
        asymptoticConst α / (2 * (d : ℝ)) := by
      simp_rw [div_eq_inv_mul]
      rw [integral_const_mul, integral_leakyReLUNormDev_two hd α]
      ring
    have h3 : ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 3 / 3 ∂P =
        (1 / 3 : ℝ) * ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 3 ∂P := by
      have hrew : (fun Z : Fin d → ℝ ↦ (leakyReLUNormDev d α Z) ^ 3 / 3) =
          fun Z ↦ (1 / 3 : ℝ) * (leakyReLUNormDev d α Z) ^ 3 := by
        ext Z; ring
      rw [hrew, integral_const_mul]
    rw [hsplit1, hsplit2, integral_leakyReLUNormDev_one d α, h2, h3]
    ring
  have hsub_eq : ∫ Z : Fin d → ℝ,
      Real.log (1 + leakyReLUNormDev d α Z) -
        ((leakyReLUNormDev d α Z - (leakyReLUNormDev d α Z) ^ 2 / 2) +
          (leakyReLUNormDev d α Z) ^ 3 / 3) ∂P =
      (∫ Z : Fin d → ℝ, Real.log (1 + leakyReLUNormDev d α Z) ∂P) -
        ∫ Z : Fin d → ℝ,
          ((leakyReLUNormDev d α Z - (leakyReLUNormDev d α Z) ^ 2 / 2) +
            (leakyReLUNormDev d α Z) ^ 3 / 3) ∂P :=
    integral_sub hint_log hintQ
  dsimp only
  rw [hsub_eq, hQ_eq]
  ring

/-- Equation `AsymtoticExpansionIdalpha` of **Theorem `AsymptoticExpansion`**
(`arXiv:2602.10949v2`, `main.tex:412`): for `α ≠ 0`,
`I(d, α) = (1 / 2) * log (d * (1 + α^2) / 2) - C_α / (4 * d) + O_α(d^{-2})`.
The factor `1 / 2` in `I(d, α) = (1 / 2) * E[log S_d]` scales the `-C_α / (2 * d)` term of
`E[log(1 + Δ_d)]` to `-C_α / (4 * d)`. -/
theorem lyapunovIntegral_asymptotic {α : ℝ} (hα : α ≠ 0) :
    (fun d : ℕ ↦ lyapunovIntegral d α -
      ((1 / 2 : ℝ) * Real.log ((d : ℝ) * (1 + α ^ 2) / 2) -
        asymptoticConst α / (4 * (d : ℝ)))) =O[atTop] (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹) := by
  have hscaled := (integral_log_one_add_sub_quadratic_isBigO hα).const_mul_left (1 / 2)
  refine hscaled.congr' (eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩) EventuallyEq.rfl
  dsimp only
  rw [integral_log_one_add_leakyReLUNormDev hd hα, leakyReLUSqMean_def]
  have hlog : Real.log ((d : ℝ) * ((1 + α ^ 2) / 2)) = Real.log ((d : ℝ) * (1 + α ^ 2) / 2) := by
    congr 1; ring
  rw [hlog]
  ring

/-- Equation `AsymtoticExpansionGaussian` of **Theorem `AsymptoticExpansion`**
(`arXiv:2602.10949v2`, `main.tex:418`): for `α ≠ 0` and `σ > 0`,
`log σ + I(d, α) = (1 / 2) * log (σ^2 * d * (1 + α^2) / 2) - C_α / (4 * d) + O_{α,σ}(d^{-2})`. -/
theorem lyapunovGaussian_asymptotic {α σ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ) :
    (fun d : ℕ ↦ (Real.log σ + lyapunovIntegral d α) -
      ((1 / 2 : ℝ) * Real.log (σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2) -
        asymptoticConst α / (4 * (d : ℝ)))) =O[atTop] (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹) := by
  refine (lyapunovIntegral_asymptotic hα).congr' (eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩)
    EventuallyEq.rfl
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1α_pos : 0 < 1 + α ^ 2 := by positivity
  have hprod : σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2 = σ ^ 2 * ((d : ℝ) * (1 + α ^ 2) / 2) := by
    ring
  dsimp only
  rw [hprod, Real.log_mul (sq_pos_of_pos hσ).ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
  ring

private lemma asymptoticConst_one : asymptoticConst 1 = 2 := by
  rw [asymptoticConst_def]
  norm_num

/-- Equation `AsymtoticExpansionOrthogonal` of **Theorem `AsymptoticExpansion`**
(`arXiv:2602.10949v2`, `main.tex:421`): for `α ≠ 0` and `η > 0`,
`log η + I(d, α) - I(d, 1) = (1 / 2) * log (η^2 * (1 + α^2) / 2) - (C_α - 2) / (4 * d) + O(d^{-2})`.
Since `C_1 = 2`, subtracting `-C_1 / (4 * d)` gives `-(C_α - 2) / (4 * d)`. -/
theorem lyapunovOrthogonal_asymptotic {α η : ℝ} (hα : α ≠ 0) (hη : 0 < η) :
    (fun d : ℕ ↦ (Real.log η + lyapunovIntegral d α - lyapunovIntegral d 1) -
      ((1 / 2 : ℝ) * Real.log (η ^ 2 * (1 + α ^ 2) / 2) -
        (asymptoticConst α - 2) / (4 * (d : ℝ)))) =O[atTop] (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹) := by
  have hsub := (lyapunovIntegral_asymptotic hα).sub (lyapunovIntegral_asymptotic one_ne_zero)
  refine hsub.congr' (eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩) EventuallyEq.rfl
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1α_pos : 0 < 1 + α ^ 2 := by positivity
  have h1 : (d : ℝ) * (1 + (1 : ℝ) ^ 2) / 2 = d := by ring
  have h2 : Real.log (η ^ 2 * (1 + α ^ 2) / 2) =
      2 * Real.log η + Real.log ((d : ℝ) * (1 + α ^ 2) / 2) - Real.log (d : ℝ) := by
    have harg : η ^ 2 * (1 + α ^ 2) / 2 =
        (η ^ 2 * ((d : ℝ) * (1 + α ^ 2) / 2)) / (d : ℝ) := by
      field_simp [hd_pos.ne']
    rw [harg, Real.log_div (mul_pos (sq_pos_of_pos hη) (by positivity)).ne' hd_pos.ne',
      Real.log_mul (sq_pos_of_pos hη).ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
  dsimp only
  rw [h1, h2, asymptoticConst_one]
  ring

/-- **Corollary (`main.tex:425`, He initialization rate)**: for `α ≠ 0`,
`log (heStdDev d α) + I(d, α) = O_α(d⁻¹)`. -/
theorem heLyapunov_isBigO_inv {α : ℝ} (hα : α ≠ 0) :
    (fun d : ℕ ↦ Real.log (heStdDev d α) + lyapunovIntegral d α) =O[atTop]
      (fun d : ℕ ↦ ((d : ℝ))⁻¹) := by
  have h1 : (fun d : ℕ ↦ lyapunovIntegral d α -
      ((1 / 2 : ℝ) * Real.log ((d : ℝ) * (1 + α ^ 2) / 2) -
        asymptoticConst α / (4 * (d : ℝ)))) =O[atTop] (fun d : ℕ ↦ ((d : ℝ))⁻¹) := by
    refine (lyapunovIntegral_asymptotic hα).trans (Asymptotics.isBigO_iff.mpr
      ⟨1, eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩)
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hd_pos : (0 : ℝ) < d := zero_lt_one.trans_le hd_ge1
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd_pos)),
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos),
      inv_le_inv₀ (sq_pos_of_pos hd_pos) hd_pos]
    exact le_self_pow₀ hd_ge1 (by norm_num)
  have h2 : (fun d : ℕ ↦ -(asymptoticConst α / (4 * (d : ℝ)))) =O[atTop]
      (fun d : ℕ ↦ ((d : ℝ))⁻¹) := by
    have h := (Asymptotics.isBigO_refl (fun d : ℕ ↦ ((d : ℝ))⁻¹) atTop).const_mul_left
      (-(asymptoticConst α / 4))
    refine h.congr' (Eventually.of_forall fun d ↦ ?_) EventuallyEq.rfl
    ring
  refine (h1.add h2).congr' (eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩) EventuallyEq.rfl
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1α_pos : 0 < 1 + α ^ 2 := by positivity
  have hhe : Real.log (heStdDev d α) = -(1 / 2 : ℝ) * Real.log ((d : ℝ) * (1 + α ^ 2) / 2) := by
    rw [heStdDev_def]
    have hpos : 0 < 2 / ((d : ℝ) * (1 + α ^ 2)) := by positivity
    have hinv : 2 / ((d : ℝ) * (1 + α ^ 2)) = ((d : ℝ) * (1 + α ^ 2) / 2)⁻¹ := by
      field_simp [hd_pos.ne', h1α_pos.ne']
    rw [Real.log_sqrt hpos.le, hinv, Real.log_inv]
    ring
  dsimp only
  rw [hhe]
  ring

/-- **Corollary (`main.tex:425`, He initialization limit)**: for `α ≠ 0`,
`log (heStdDev d α) + I(d, α) → 0` as `d → ∞`. -/
theorem heLyapunov_tendsto_zero {α : ℝ} (hα : α ≠ 0) :
    Tendsto (fun d : ℕ ↦ Real.log (heStdDev d α) + lyapunovIntegral d α) atTop (𝓝 0) :=
  (heLyapunov_isBigO_inv hα).trans_tendsto
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop |>.congr
      (fun _ ↦ one_div _))

/-- **Corollary (`main.tex:425`, orthogonal scaling limit)**: for `α ≠ 0` and `η > 0`,
`log η + I(d, α) - I(d, 1) → (1 / 2) * log (η^2 * (1 + α^2) / 2)` as `d → ∞`. -/
theorem lyapunovOrthogonal_tendsto {α η : ℝ} (hα : α ≠ 0) (hη : 0 < η) :
    Tendsto (fun d : ℕ ↦ Real.log η + lyapunovIntegral d α - lyapunovIntegral d 1) atTop
      (𝓝 ((1 / 2 : ℝ) * Real.log (η ^ 2 * (1 + α ^ 2) / 2))) := by
  have h1 : (fun d : ℕ ↦ (Real.log η + lyapunovIntegral d α - lyapunovIntegral d 1) -
      ((1 / 2 : ℝ) * Real.log (η ^ 2 * (1 + α ^ 2) / 2) -
        (asymptoticConst α - 2) / (4 * (d : ℝ)))) =O[atTop] (fun d : ℕ ↦ ((d : ℝ))⁻¹) := by
    refine (lyapunovOrthogonal_asymptotic hα hη).trans (Asymptotics.isBigO_iff.mpr
      ⟨1, eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩)
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hd_pos : (0 : ℝ) < d := zero_lt_one.trans_le hd_ge1
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd_pos)),
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos),
      inv_le_inv₀ (sq_pos_of_pos hd_pos) hd_pos]
    exact le_self_pow₀ hd_ge1 (by norm_num)
  have htend0 : Tendsto (fun d : ℕ ↦ (Real.log η + lyapunovIntegral d α - lyapunovIntegral d 1) -
      ((1 / 2 : ℝ) * Real.log (η ^ 2 * (1 + α ^ 2) / 2) -
        (asymptoticConst α - 2) / (4 * (d : ℝ)))) atTop (𝓝 0) :=
    h1.trans_tendsto
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop |>.congr
        (fun _ ↦ one_div _))
  have htend_inv : Tendsto (fun d : ℕ ↦ (asymptoticConst α - 2) / (4 * (d : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (asymptoticConst α - 2) / 4)).div_atTop
      tendsto_natCast_atTop_atTop
    refine h.congr (fun d ↦ by ring)
  have htend_sub := htend0.sub htend_inv
  have htend_add := htend_sub.add_const ((1 / 2 : ℝ) * Real.log (η ^ 2 * (1 + α ^ 2) / 2))
  simp only [zero_sub] at htend_add
  have hlim : -(0 : ℝ) + (1 / 2 : ℝ) * Real.log (η ^ 2 * (1 + α ^ 2) / 2) =
      (1 / 2 : ℝ) * Real.log (η ^ 2 * (1 + α ^ 2) / 2) := by ring
  rw [hlim] at htend_add
  exact htend_add.congr (fun d ↦ by ring)

private lemma not_const_div_nat_isBigO_inv_sq {c : ℝ} (hc : c ≠ 0) :
    ¬ ((fun d : ℕ ↦ c / (d : ℝ)) =O[atTop] (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹)) := by
  intro hbig
  obtain ⟨M, hM⟩ := hbig.bound
  have htend : Tendsto (fun d : ℕ ↦ M / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ d : ℕ in atTop, M / (d : ℝ) < |c| :=
    htend.eventually (gt_mem_nhds (abs_pos.mpr hc))
  obtain ⟨d, hd1, hM_lt, hbig_d⟩ := ((eventually_ge_atTop 1).and (hev.and hM)).exists
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hd_pos, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd_pos))] at hbig_d
  have hle : |c| ≤ M / (d : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hbig_d hd_pos.le
    have h1 : |c| / (d : ℝ) * (d : ℝ) = |c| := div_mul_cancel₀ _ hd_pos.ne'
    have h2 : M * ((d : ℝ) ^ 2)⁻¹ * (d : ℝ) = M / (d : ℝ) := by
      field_simp [hd_pos.ne']
    rw [h1, h2] at hmul
    exact hmul
  linarith

/-- Sharpness check for the `O(1/d)` coefficient in `AsymtoticExpansionIdalpha`
(`arXiv:2602.10949v2`, `main.tex:412`): for every `α ≠ 0`, the `1/d` coefficient `-C_α / 4`
in Theorem `AsymptoticExpansion` cannot be replaced by `-C_α / 2`, i.e.,
`I(d, α) - ((1/2) * log(d * (1 + α^2) / 2) - C_α / (2 * d))` is not `O(d^{-2})`. -/
theorem not_lyapunovIntegral_asymptotic_half_coeff {α : ℝ} (hα : α ≠ 0) :
    ¬ ((fun d : ℕ ↦ lyapunovIntegral d α -
      ((1 / 2 : ℝ) * Real.log ((d : ℝ) * (1 + α ^ 2) / 2) -
        asymptoticConst α / (2 * (d : ℝ)))) =O[atTop] (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹)) := by
  intro hpaper
  have hdiff := (lyapunovIntegral_asymptotic hα).sub hpaper
  have hc_ne : -(asymptoticConst α / 4) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (asymptoticConst_pos α).ne' (by norm_num))
  refine not_const_div_nat_isBigO_inv_sq hc_ne ?_
  refine hdiff.congr' (eventually_atTop.mpr ⟨1, fun d _ ↦ ?_⟩) EventuallyEq.rfl
  ring

/-- Sharpness check for the `O(1/d)` coefficient in `AsymtoticExpansionOrthogonal`
(`arXiv:2602.10949v2`, `main.tex:421`): for every `α ≠ 0` and `η > 0`, the `1/d` coefficient
`-(C_α - 2) / 4` in Theorem `AsymptoticExpansion` cannot be replaced by `-(C_α + 2) / 2`, i.e.,
`log η + I(d, α) - I(d, 1) - ((1/2) * log(η^2 * (1 + α^2) / 2) - (C_α + 2) / (2 * d))`
is not `O(d^{-2})`. -/
theorem not_lyapunovOrthogonal_asymptotic_paper_coeff {α η : ℝ} (hα : α ≠ 0) (hη : 0 < η) :
    ¬ ((fun d : ℕ ↦ (Real.log η + lyapunovIntegral d α - lyapunovIntegral d 1) -
      ((1 / 2 : ℝ) * Real.log (η ^ 2 * (1 + α ^ 2) / 2) -
        (asymptoticConst α + 2) / (2 * (d : ℝ)))) =O[atTop] (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹)) := by
  intro hpaper
  have hdiff := (lyapunovOrthogonal_asymptotic hα hη).sub hpaper
  have hc_ne : -(asymptoticConst α + 6) / 4 ≠ 0 := by
    have hpos : 0 < asymptoticConst α + 6 := by positivity [asymptoticConst_pos α]
    exact div_ne_zero (neg_ne_zero.mpr hpos.ne') (by norm_num)
  refine not_const_div_nat_isBigO_inv_sq hc_ne ?_
  refine hdiff.congr' (eventually_atTop.mpr ⟨1, fun d _ ↦ ?_⟩) EventuallyEq.rfl
  ring

/-- Sharpness check for the `O(1/d)` coefficient in `AsymtoticExpansionGaussian`
(`arXiv:2602.10949v2`, `main.tex:418`): for every `α ≠ 0` and `σ > 0`, the `1/d` coefficient
`-C_α / 4` in Theorem `AsymptoticExpansion` cannot be replaced by `-C_α / 2`, i.e.,
`log σ + I(d, α) - ((1/2) * log(σ^2 * d * (1 + α^2) / 2) - C_α / (2 * d))`
is not `O(d^{-2})`. -/
theorem not_lyapunovGaussian_asymptotic_half_coeff {α σ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ) :
    ¬ ((fun d : ℕ ↦ (Real.log σ + lyapunovIntegral d α) -
      ((1 / 2 : ℝ) * Real.log (σ ^ 2 * (d : ℝ) * (1 + α ^ 2) / 2) -
        asymptoticConst α / (2 * (d : ℝ)))) =O[atTop] (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹)) := by
  intro hpaper
  have hdiff := (lyapunovGaussian_asymptotic hα hσ).sub hpaper
  have hc_ne : -(asymptoticConst α / 4) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (asymptoticConst_pos α).ne' (by norm_num))
  refine not_const_div_nat_isBigO_inv_sq hc_ne ?_
  refine hdiff.congr' (eventually_atTop.mpr ⟨1, fun d _ ↦ ?_⟩) EventuallyEq.rfl
  ring

end Papers.arxiv_2602_10949

end
