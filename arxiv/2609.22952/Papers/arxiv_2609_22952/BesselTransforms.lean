module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, Sibusiso Sibisi,
   "Representation-free Densities of Ratios and Powers of Stable Variables", arXiv:2609.22952,
   https://arxiv.org/abs/2609.22952. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.BesselI
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

/-!
# Modified Bessel Identities and Laplace Transforms

Formalizes the modified Bessel identities and Laplace transforms needed in Section 4 (`sec:GGC`)
and Table 3 (`table:GGCCD`, cases `BFRYGGC` and `halfgenBFRYGGC`) of Sibisi and Sibisi,
*Representation-free Densities of Ratios and Powers of Stable Variables* (`arXiv:2609.22952`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_22952.one_sub_exp_neg_eq_besselI_half`: $1 - e^{-x}$ via $I_{1/2}(x/2)$.
* `Papers.arxiv_2609_22952.laplace_exp_neg_half_besselI_zero`: Laplace transform of
  $e^{-x/2} I_0(x/2)$.
* `Papers.arxiv_2609_22952.laplace_besselI_mu`,
  `Papers.arxiv_2609_22952.integral_besselI_mu_eq_one`: Laplace transform and unit-mass
  normalization of $(\mu / x) e^{-x/2} I_\mu(x/2)$.
-/

public section

namespace Papers.arxiv_2609_22952

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-- Identity relating $1 - e^{-x}$ to the modified Bessel function of order $1/2$. -/
theorem one_sub_exp_neg_eq_besselI_half {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) =
      Real.sqrt (Real.pi * x) * Real.exp (-(x / 2)) * Real.besselI (1 / 2) (x / 2) := by
  have h := Real.sqrt_mul_exp_neg_mul_besselI_one_half (half_pos hx)
  rw [show 2 * Real.pi * (x / 2) = Real.pi * x by ring, show -2 * (x / 2) = -x by ring] at h
  exact h.symm

private lemma aesm_exp_rpow_besselI (ν r p : ℝ) :
    AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-(p * y)) * y ^ r * Real.besselI ν y)
      (volume.restrict (Ioi 0)) :=
  (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
    (measurable_id.pow_const r)).mul
    (Real.measurable_besselI.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable

private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-(c * x))) (-c * Real.exp (-(c * t))) t :=
  (((hasDerivAt_id t).const_mul c).neg.exp).congr_deriv (by simp; ring)

/-- Laplace transform of $e^{-x/2} I_0(x/2)$ for $s > 0$. -/
theorem laplace_exp_neg_half_besselI_zero {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi 0, Real.exp (-(s * x)) * (Real.exp (-(x / 2)) * Real.besselI 0 (x / 2)) =
      (Real.sqrt (s * (1 + s)))⁻¹ := by
  have hpi := Real.pi_ne_zero; have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let f : ℝ → ℝ → ℝ := fun x θ ↦ Real.exp (-((s + (1 - Real.cos θ) / 2) * x))
  have hinner (x : ℝ) : Real.exp (-(s * x)) * (Real.exp (-(x / 2)) * Real.besselI 0 (x / 2)) =
      (2 * Real.pi)⁻¹ * ∫ θ in Ioc (-Real.pi) Real.pi, f x θ := by
    have h0 := Real.integral_exp_mul_cos_mul_cos (x / 2) 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h0
    rw [← intervalIntegral.integral_of_le hpi_le,
      show (∫ θ in -Real.pi..Real.pi, f x θ) = (Real.exp (-(s * x)) * Real.exp (-(x / 2))) *
          ∫ θ in -Real.pi..Real.pi, Real.exp (x / 2 * Real.cos θ) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by
          dsimp [f]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring, h0]
    field_simp [hpi]
  have hf_int : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * (1 : ℝ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (-Real.pi) Real.pi))) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).integrable.mul_prod
        (integrableOn_const (C := (1 : ℝ))
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p ⟨hp1, _⟩
    have hcos : 0 ≤ (1 - Real.cos p.2) / 2 := by linarith [Real.cos_le_one p.2]
    dsimp [f, Function.uncurry]; rw [abs_of_nonneg (Real.exp_pos _).le, mul_one]
    exact Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hp1])
  let g : ℝ → ℝ := fun θ ↦ (s + (1 - Real.cos θ) / 2)⁻¹
  have h_x (θ : ℝ) : (∫ x in Ioi 0, f x θ) = g θ := by
    have hi := integral_exp_mul_Ioi (neg_lt_zero.mpr (by linarith [Real.cos_le_one θ] :
      0 < s + (1 - Real.cos θ) / 2)) 0
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ by dsimp [f]; congr 1; ring :
        ∀ x ∈ Ioi 0, f x θ = Real.exp (-(s + (1 - Real.cos θ) / 2) * x)), hi,
      mul_zero, Real.exp_zero, neg_div, div_eq_inv_mul, mul_one, neg_inv, neg_neg]
  have hg_cont : Continuous g := Continuous.inv₀ (by fun_prop) fun θ ↦ by
    linarith [Real.cos_le_one θ]
  have heven : ∫ θ in -Real.pi..Real.pi, g θ = 2 * ∫ θ in 0..Real.pi, g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi),
      show (∫ θ in -Real.pi..0, g θ) = ∫ θ in 0..Real.pi, g θ by
        have h := intervalIntegral.integral_comp_neg g (a := 0) (b := Real.pi)
        simp only [neg_zero, g, Real.cos_neg] at h; exact h.symm, two_mul]
  let c : ℝ := Real.sqrt ((1 + s) / s)
  let F : ℝ → ℝ := fun θ ↦ 2 * (Real.sqrt (s * (1 + s)))⁻¹ * Real.arctan (c * Real.tan (θ / 2))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hF_deriv : ∀ b ∈ Ico 0 Real.pi, ∀ θ ∈ uIcc 0 b, HasDerivAt F (g θ) θ := by
    intro b ⟨hb0, hbπ⟩ θ hθ
    rw [uIcc_of_le hb0] at hθ; obtain ⟨hθ0, hθb⟩ := hθ
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    refine (((Real.hasDerivAt_arctan _).comp θ (((Real.hasDerivAt_tan hcos_pos.ne').comp θ
      ((hasDerivAt_id θ).div_const 2)).const_mul c)).const_mul
      (2 * (Real.sqrt (s * (1 + s)))⁻¹)).congr_deriv ?_
    have hcsq : c ^ 2 = (1 + s) / s := Real.sq_sqrt (by positivity)
    have hratio : c * (Real.sqrt (s * (1 + s)))⁻¹ = s⁻¹ :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
        rw [mul_pow, inv_pow, hcsq, Real.sq_sqrt (by positivity)]; field_simp)
    have hcos2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      simpa [two_mul, sq] using Real.cos_add (θ / 2) (θ / 2)
    have hden : s * (1 + (c * Real.tan (θ / 2)) ^ 2) * Real.cos (θ / 2) ^ 2 =
        s + (1 - Real.cos θ) / 2 := by
      rw [Real.tan_eq_sin_div_cos, mul_pow, div_pow, hcsq, hcos2]
      field_simp [hcos_pos.ne']; linear_combination (2 * s + 1) * Real.sin_sq_add_cos_sq (θ / 2)
    dsimp [g]; rw [← hden]; simp only [one_div]
    rw [show 2 * (Real.sqrt (s * (1 + s)))⁻¹ * ((1 + (c * Real.tan (θ / 2)) ^ 2)⁻¹ *
        (c * ((Real.cos (θ / 2) ^ 2)⁻¹ * 2⁻¹))) = (c * (Real.sqrt (s * (1 + s)))⁻¹) *
        ((1 + (c * Real.tan (θ / 2)) ^ 2) * Real.cos (θ / 2) ^ 2)⁻¹ by rw [mul_inv]; ring,
      hratio, ← mul_inv]; ring_nf
  have h0pi : ∫ θ in 0..Real.pi, g θ = Real.pi * (Real.sqrt (s * (1 + s)))⁻¹ := by
    have htan_lim : Tendsto (fun b : ℝ ↦ Real.tan (b / 2)) (𝓝[<] Real.pi) atTop :=
      Real.tendsto_tan_pi_div_two.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun b (hb : b < Real.pi) ↦
          show b / 2 < Real.pi / 2 by linarith))
    have hF_ev : ∀ᶠ b in 𝓝[<] Real.pi, ∫ θ in 0..b, g θ = F b := by
      filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds Real.pi_pos)] with b hbπ hb0
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (hF_deriv b ⟨hb0.le, hbπ⟩)
        (hg_cont.intervalIntegrable 0 b)
      have hF0 : F 0 = 0 := by simp [F]
      linarith
    exact (tendsto_nhds_unique (((intervalIntegral.continuous_primitive
        (fun a b ↦ hg_cont.intervalIntegrable a b) 0).continuousWithinAt.tendsto).congr' hF_ev)
      (((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (htan_lim.const_mul_atTop hc_pos)).const_mul _)).trans (by ring)
  calc ∫ x in Ioi 0, Real.exp (-(s * x)) * (Real.exp (-(x / 2)) * Real.besselI 0 (x / 2))
      = (2 * Real.pi)⁻¹ * ∫ x in Ioi 0, ∫ θ in Ioc (-Real.pi) Real.pi, f x θ := by
          simp_rw [hinner, integral_const_mul]
    _ = (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, g θ := by
          rw [integral_integral_swap hf_int]; simp_rw [h_x, intervalIntegral.integral_of_le hpi_le]
    _ = (Real.sqrt (s * (1 + s)))⁻¹ := by rw [heven, h0pi]; field_simp [hpi]

private lemma integrableOn_exp_neg_mul_rpow {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(a * y)) * y ^ (r - 1)) (Ioi 0) := by
  have hg : IntegrableOn (fun y : ℝ ↦ Real.exp (-(a * y)) * (a * y) ^ (r - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ ↦ Real.exp (-t) * t ^ (r - 1)) 0 ha).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hr)
  refine IntegrableOn.congr_fun (hg.const_mul (a ^ (-(r - 1)))) (fun y (hy : 0 < y) ↦ ?_)
    measurableSet_Ioi
  rw [Real.mul_rpow ha.le hy.le, ← mul_assoc, mul_comm (a ^ (-(r - 1))), mul_assoc,
    ← mul_assoc (a ^ (-(r - 1))), ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma besselI_le_rpow_mul_exp {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    ∃ C > 0, ∀ y : ℝ, 0 < y → 0 ≤ Real.besselI ν y ∧ Real.besselI ν y ≤ C * y ^ ν * Real.exp y := by
  obtain ⟨_, C, _, hC, hbd⟩ := Real.exists_besselI_bounds (by linarith : -1 < ν)
  refine ⟨C, hC, fun y hy ↦ ⟨(Real.besselI_pos (by linarith) hy).le, ?_⟩⟩
  have h1 : (1 + y) ^ (-ν - 1 / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  calc Real.besselI ν y ≤ C * y ^ ν * (1 + y) ^ (-ν - 1 / 2) * Real.exp y := (hbd y hy).2
    _ = C * y ^ ν * Real.exp y * (1 + y) ^ (-ν - 1 / 2) := by ring
    _ ≤ C * y ^ ν * Real.exp y * 1 := by gcongr
    _ = C * y ^ ν * Real.exp y := mul_one _

private lemma integrableOn_exp_neg_mul_rpow_besselI {ν r p : ℝ} (hν : -1 / 2 ≤ ν)
    (hνr : 0 < ν + r + 1) (hp : 1 < p) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(p * y)) * y ^ r * Real.besselI ν y) (Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := besselI_le_rpow_mul_exp hν
  refine ((integrableOn_exp_neg_mul_rpow (sub_pos.mpr hp) hνr).const_mul C).mono'
    (aesm_exp_rpow_besselI ν r p) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _))
    (hbd y hy).1)]
  calc Real.exp (-(p * y)) * y ^ r * Real.besselI ν y
      ≤ Real.exp (-(p * y)) * y ^ r * (C * y ^ ν * Real.exp y) := by gcongr; exact (hbd y hy).2
    _ = C * ((Real.exp (-(p * y)) * Real.exp y) * (y ^ r * y ^ ν)) := by ring
    _ = C * (Real.exp (-((p - 1) * y)) * y ^ ((ν + r + 1) - 1)) := by
        rw [← Real.exp_add, ← Real.rpow_add hy,
          show -(p * y) + y = -((p - 1) * y) by ring, show r + ν = (ν + r + 1) - 1 by ring]

private lemma integrableOn_exp_neg_mul_pow_besselI {ν p : ℝ} (hν : -1 / 2 ≤ ν) (hp : 1 < p)
    (k : ℕ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(p * y)) * y ^ k * Real.besselI ν y) (Ioi 0) := by
  simpa only [Real.rpow_natCast] using
    integrableOn_exp_neg_mul_rpow_besselI hν (r := k) (by linarith : 0 < ν + k + 1) hp

private lemma tendsto_exp_neg_mul_pow_besselI {ν p : ℝ} (hν : 0 < ν) (hp : 1 < p) (k : ℕ) :
    Tendsto (fun y : ℝ ↦ Real.exp (-(p * y)) * y ^ k * Real.besselI ν y) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y : ℝ ↦ Real.exp (-(p * y)) * y ^ k * Real.besselI ν y) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := besselI_le_rpow_mul_exp (by linarith : -1 / 2 ≤ ν)
  have h_le (y : ℝ) (hy : 0 < y) :
      0 ≤ Real.exp (-(p * y)) * y ^ k * Real.besselI ν y ∧
      Real.exp (-(p * y)) * y ^ k * Real.besselI ν y ≤
        C * (y ^ (ν + k) * Real.exp (-((p - 1) * y))) := by
    refine ⟨mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hy.le k)) (hbd y hy).1, ?_⟩
    calc Real.exp (-(p * y)) * y ^ k * Real.besselI ν y
        ≤ Real.exp (-(p * y)) * y ^ k * (C * y ^ ν * Real.exp y) := by gcongr; exact (hbd y hy).2
      _ = C * ((y ^ k * y ^ ν) * (Real.exp (-(p * y)) * Real.exp y)) := by ring
      _ = _ := by
          rw [← Real.rpow_natCast y k, ← Real.rpow_add hy, add_comm, ← Real.exp_add]; congr 3; ring
  have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (-((p - 1) * y))) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-((p - 1) * y))).tendsto
      0).mono_left nhdsWithin_le_nhds
  have hp0 : Tendsto (fun y : ℝ ↦ y ^ (ν + k)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by positivity : ν + k ≠ 0)] using
      ((Real.continuous_rpow_const (by positivity : 0 ≤ ν + k)).tendsto 0).mono_left
        nhdsWithin_le_nhds
  have htop : Tendsto (fun y : ℝ ↦ C * (y ^ (ν + k) * Real.exp (-((p - 1) * y)))) atTop (𝓝 0) :=
    (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ν + k) (p - 1)
      (sub_pos.mpr hp)).const_mul C).congr fun y ↦ by rw [← neg_mul, neg_sub]).trans
      (by simp)
  exact ⟨squeeze_zero' (eventually_nhdsWithin_of_forall fun y hy ↦ (h_le y hy).1)
      (eventually_nhdsWithin_of_forall fun y hy ↦ (h_le y hy).2)
      (by simpa using (hp0.mul hexp0).const_mul C),
    squeeze_zero' ((eventually_gt_atTop 0).mono fun y hy ↦ (h_le y hy).1)
      ((eventually_gt_atTop 0).mono fun y hy ↦ (h_le y hy).2) htop⟩

private lemma hasDerivAt_laplace_bessel_rpow {μ r p₀ : ℝ} (hμ : -1 / 2 ≤ μ)
    (hμr : 0 < μ + r + 1) (hp₀ : 1 < p₀) :
    HasDerivAt (fun p : ℝ ↦ ∫ y in Ioi 0, Real.exp (-(p * y)) * y ^ r * Real.besselI μ y)
      (-(∫ y in Ioi 0, Real.exp (-(p₀ * y)) * y ^ (r + 1) * Real.besselI μ y)) p₀ := by
  obtain ⟨C, _, hbd⟩ := besselI_le_rpow_mul_exp hμ
  let q : ℝ := (1 + p₀) / 2
  have hq : 1 < q := by dsimp [q]; linarith
  let F : ℝ → ℝ → ℝ := fun p y ↦ Real.exp (-(p * y)) * y ^ r * Real.besselI μ y
  let F' : ℝ → ℝ → ℝ := fun p y ↦ -(Real.exp (-(p * y)) * y ^ (r + 1) * Real.besselI μ y)
  let bound : ℝ → ℝ := fun y ↦ C * (Real.exp (-((q - 1) * y)) * y ^ ((μ + r + 2) - 1))
  have h_bound : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ∀ p ∈ Ioi q, ‖F' p y‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y) p (hp : q < p)
    have hexp1 : Real.exp (-(p * y)) ≤ Real.exp (-(q * y)) := Real.exp_le_exp.mpr (by nlinarith)
    dsimp [F', bound]; rw [abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg hy.le _)) (hbd y hy).1)]
    calc Real.exp (-(p * y)) * y ^ (r + 1) * Real.besselI μ y
        ≤ Real.exp (-(q * y)) * y ^ (r + 1) * (C * y ^ μ * Real.exp y) := by
          gcongr; exacts [(hbd y hy).1, (hbd y hy).2]
      _ = C * ((Real.exp (-(q * y)) * Real.exp y) * (y ^ (r + 1) * y ^ μ)) := by ring
      _ = _ := by
          rw [← Real.exp_add, ← Real.rpow_add hy]
          rw [show -(q * y) + y = -((q - 1) * y) by ring, show r + 1 + μ = μ + r + 2 - 1 by ring]
  have h_diff : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ∀ p ∈ Ioi q,
      HasDerivAt (fun t ↦ F t y) (F' p y) p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y) p _
    refine (((hasDerivAt_exp_neg_mul y p).mul_const (y ^ r * Real.besselI μ y))
      |>.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp [F]; rw [mul_comm t y, mul_assoc])).congr_deriv ?_
    dsimp [F']; rw [Real.rpow_add_one hy.ne', mul_comm y p]; ring
  simpa [F, F', integral_neg] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (by dsimp [q]; linarith : q < p₀))
    (Eventually.of_forall (aesm_exp_rpow_besselI μ r))
    (integrableOn_exp_neg_mul_rpow_besselI hμ hμr hp₀)
    (aesm_exp_rpow_besselI μ (r + 1) p₀).neg h_bound
    ((integrableOn_exp_neg_mul_rpow (sub_pos.mpr hq) (by linarith)).const_mul C) h_diff).2

private lemma hasDerivAt_laplace_bessel_pow {μ p₀ : ℝ} (hμ : -1 / 2 ≤ μ) (hp₀ : 1 < p₀) (k : ℕ) :
    HasDerivAt (fun p : ℝ ↦ ∫ y in Ioi 0, Real.exp (-(p * y)) * y ^ k * Real.besselI μ y)
      (-(∫ y in Ioi 0, Real.exp (-(p₀ * y)) * y ^ (k + 1) * Real.besselI μ y)) p₀ := by
  simpa only [Real.rpow_natCast, ← Nat.cast_succ] using
    hasDerivAt_laplace_bessel_rpow hμ (r := k) (by linarith) hp₀

private lemma besselM_ode {μ p : ℝ} (hμ : 0 < μ) (hp : 1 < p) :
    (p ^ 2 - 1) * (∫ y in Ioi 0, Real.exp (-(p * y)) * y ^ 2 * Real.besselI μ y) -
      3 * p * (∫ y in Ioi 0, Real.exp (-(p * y)) * y * Real.besselI μ y) +
      (1 - μ ^ 2) * (∫ y in Ioi 0, Real.exp (-(p * y)) * Real.besselI μ y) = 0 := by
  have hμ0 : -1 / 2 ≤ μ := by linarith
  have hMi (ν' : ℝ) (hν' : -1 / 2 ≤ ν') (k : ℕ) :=
    integrableOn_exp_neg_mul_pow_besselI hν' hp k
  have hM0 := hMi μ hμ0 0; have hM1 := hMi μ hμ0 1; have hM2 := hMi μ hμ0 2
  have hN1 := hMi (μ + 1) (by linarith) 1; have hN2 := hMi (μ + 1) (by linarith) 2
  let u₁ : ℝ → ℝ := fun y ↦ Real.exp (-(p * y)) * y
  let u₁' : ℝ → ℝ := fun y ↦ Real.exp (-(p * y)) * (1 - p * y)
  let v₁ : ℝ → ℝ := fun y ↦ y * deriv (Real.besselI μ) y
  let v₁' : ℝ → ℝ := fun y ↦ deriv (Real.besselI μ) y + y * deriv (deriv (Real.besselI μ)) y
  let u₂ : ℝ → ℝ := fun y ↦ Real.exp (-(p * y)) * (y - p * y ^ 2)
  let u₂' : ℝ → ℝ := fun y ↦ Real.exp (-(p * y)) * (p ^ 2 * y ^ 2 - 3 * p * y + 1)
  have hu₁ : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt u₁ (u₁' y) y := fun y _ ↦
    ((hasDerivAt_exp_neg_mul p y).mul (hasDerivAt_id y)).congr_deriv (by dsimp [u₁']; ring)
  have hv₁ : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt v₁ (v₁' y) y := fun y (hy : 0 < y) ↦ by
    have hd_eq : deriv (Real.besselI μ) =ᶠ[𝓝 y]
        fun w ↦ Real.besselI (μ + 1) w + μ / w * Real.besselI μ w :=
      Eventually.mono (isOpen_ne.mem_nhds hy.ne') fun _ hw ↦ (Real.hasDerivAt_besselI μ hw).deriv
    have hdw : DifferentiableAt ℝ
        (fun w ↦ Real.besselI (μ + 1) w + μ / w * Real.besselI μ w) y :=
      (Real.hasDerivAt_besselI (μ + 1) hy.ne').differentiableAt.add
        (((differentiableAt_const μ).div differentiableAt_id hy.ne').mul
          (Real.hasDerivAt_besselI μ hy.ne').differentiableAt)
    exact ((hasDerivAt_id y).mul (hdw.congr_of_eventuallyEq hd_eq).hasDerivAt).congr_deriv
      (by dsimp [v₁']; ring)
  have hu₂ : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt u₂ (u₂' y) y := fun y _ ↦
    ((hasDerivAt_exp_neg_mul p y).mul
      ((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).const_mul p))).congr_deriv
      (by dsimp [u₂']; simp only [pow_one]; ring)
  have hv₂ : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (Real.besselI μ) (deriv (Real.besselI μ) y) y :=
    fun y (hy : 0 < y) ↦ (Real.hasDerivAt_besselI μ hy.ne').differentiableAt.hasDerivAt
  have huv₁_eq : ∀ y ∈ Ioi (0 : ℝ), (u₁ * v₁') y =
      Real.exp (-(p * y)) * y ^ 2 * Real.besselI μ y +
        μ ^ 2 * (Real.exp (-(p * y)) * y ^ 0 * Real.besselI μ y) := fun y (hy : 0 < y) ↦ by
    have hode : y ^ 2 * deriv (deriv (Real.besselI μ)) y + y * deriv (Real.besselI μ) y =
        (y ^ 2 + μ ^ 2) * Real.besselI μ y :=
      sub_eq_zero.mp (Real.sq_mul_deriv_deriv_besselI_sub μ hy.ne')
    dsimp [u₁, v₁']; simp only [pow_zero, mul_one]
    rw [show Real.exp (-(p * y)) * y * (deriv (Real.besselI μ) y +
        y * deriv (deriv (Real.besselI μ)) y) = Real.exp (-(p * y)) *
        (y ^ 2 * deriv (deriv (Real.besselI μ)) y + y * deriv (Real.besselI μ) y) by ring, hode]
    ring
  have hu₁'v₁_eq : ∀ y ∈ Ioi (0 : ℝ), (u₁' * v₁) y =
      (Real.exp (-(p * y)) * y ^ 1 * Real.besselI (μ + 1) y -
        p * (Real.exp (-(p * y)) * y ^ 2 * Real.besselI (μ + 1) y)) +
      (μ * (Real.exp (-(p * y)) * y ^ 0 * Real.besselI μ y) -
        μ * p * (Real.exp (-(p * y)) * y ^ 1 * Real.besselI μ y)) := fun y (hy : 0 < y) ↦ by
    dsimp [u₁', v₁]; rw [(Real.hasDerivAt_besselI μ hy.ne').deriv]; field_simp [hy.ne']
  have hu₂'v₂_eq : ∀ y : ℝ, (u₂' * Real.besselI μ) y =
      p ^ 2 * (Real.exp (-(p * y)) * y ^ 2 * Real.besselI μ y) -
        3 * p * (Real.exp (-(p * y)) * y ^ 1 * Real.besselI μ y) +
        Real.exp (-(p * y)) * y ^ 0 * Real.besselI μ y := fun y ↦ by
    dsimp [u₂']; simp only [pow_zero, pow_one, mul_one]; ring
  have hu₁v₁_lim : Tendsto (u₁ * v₁) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (u₁ * v₁) atTop (𝓝 0) := by
    have hev : ∀ y ∈ Ioi (0 : ℝ), (u₁ * v₁) y =
        Real.exp (-(p * y)) * y ^ 2 * Real.besselI (μ + 1) y +
          μ * (Real.exp (-(p * y)) * y ^ 1 * Real.besselI μ y) := fun y (hy : 0 < y) ↦ by
      dsimp [u₁, v₁]; rw [(Real.hasDerivAt_besselI μ hy.ne').deriv]; field_simp [hy.ne']
    have ht1 := tendsto_exp_neg_mul_pow_besselI (by linarith : 0 < μ + 1) hp 2
    have ht2 := tendsto_exp_neg_mul_pow_besselI hμ hp 1
    exact ⟨((ht1.1.add (ht2.1.const_mul μ)).congr'
      (eventually_nhdsWithin_of_forall fun y hy ↦ (hev y hy).symm)).trans (by simp),
      ((ht1.2.add (ht2.2.const_mul μ)).congr'
        ((eventually_gt_atTop 0).mono fun y hy ↦ (hev y hy).symm)).trans (by simp)⟩
  have hu₂v₂_lim :
      Tendsto (u₂ * Real.besselI μ) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (u₂ * Real.besselI μ) atTop (𝓝 0) := by
    have hev (y : ℝ) : (u₂ * Real.besselI μ) y = Real.exp (-(p * y)) * y ^ 1 * Real.besselI μ y -
        p * (Real.exp (-(p * y)) * y ^ 2 * Real.besselI μ y) := by
      dsimp [u₂]; simp only [pow_one]; ring
    have ht1 := tendsto_exp_neg_mul_pow_besselI hμ hp 1
    have ht2 := tendsto_exp_neg_mul_pow_besselI hμ hp 2
    exact ⟨((ht1.1.sub (ht2.1.const_mul p)).congr fun y ↦ (hev y).symm).trans (by simp),
      ((ht1.2.sub (ht2.2.const_mul p)).congr fun y ↦ (hev y).symm).trans (by simp)⟩
  have hsub : IntegrableOn (fun y : ℝ ↦
      p ^ 2 * (Real.exp (-(p * y)) * y ^ 2 * Real.besselI μ y) -
        3 * p * (Real.exp (-(p * y)) * y ^ 1 * Real.besselI μ y)) (Ioi 0) :=
    (hM2.const_mul (p ^ 2)).sub (hM1.const_mul (3 * p))
  have hi_u₁'v₁ : IntegrableOn (u₁' * v₁) (Ioi 0) :=
    ((hN1.sub (hN2.const_mul p)).add ((hM0.const_mul μ).sub (hM1.const_mul (μ * p)))).congr_fun
      (fun y hy ↦ (hu₁'v₁_eq y hy).symm) measurableSet_Ioi
  have hibp1 := integral_Ioi_mul_deriv_eq_deriv_mul hu₁ hv₁
    ((hM2.add (hM0.const_mul (μ ^ 2))).congr_fun (fun y hy ↦ (huv₁_eq y hy).symm) measurableSet_Ioi)
    hi_u₁'v₁ hu₁v₁_lim.1 hu₁v₁_lim.2
  have hibp2 := integral_Ioi_mul_deriv_eq_deriv_mul hu₂ hv₂
    (hi_u₁'v₁.congr_fun (fun y _ ↦ by dsimp [u₁', v₁, u₂]; ring) measurableSet_Ioi)
    (IntegrableOn.congr_fun (hsub.add hM0) (fun y _ ↦ by
      dsimp only [Pi.add_apply]; exact (hu₂'v₂_eq y).symm) measurableSet_Ioi)
    hu₂v₂_lim.1 hu₂v₂_lim.2
  have heq_mid : ∫ y in Ioi 0, u₁' y * v₁ y = ∫ y in Ioi 0, u₂ y * deriv (Real.besselI μ) y :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp [u₁', v₁, u₂]; ring
  have heq_int : ∫ y in Ioi 0, (u₁ * v₁') y = ∫ y in Ioi 0, (u₂' * Real.besselI μ) y := by
    dsimp only [Pi.mul_apply]; linarith
  have hLHS : ∫ y in Ioi 0, (u₁ * v₁') y =
      (∫ y in Ioi 0, Real.exp (-(p * y)) * y ^ 2 * Real.besselI μ y) +
        μ ^ 2 * (∫ y in Ioi 0, Real.exp (-(p * y)) * Real.besselI μ y) := by
    rw [setIntegral_congr_fun measurableSet_Ioi huv₁_eq,
      integral_add hM2 (hM0.const_mul (μ ^ 2)), integral_const_mul]; simp only [pow_zero, mul_one]
  have hRHS : ∫ y in Ioi 0, (u₂' * Real.besselI μ) y =
      p ^ 2 * (∫ y in Ioi 0, Real.exp (-(p * y)) * y ^ 2 * Real.besselI μ y) -
        3 * p * (∫ y in Ioi 0, Real.exp (-(p * y)) * y * Real.besselI μ y) +
        (∫ y in Ioi 0, Real.exp (-(p * y)) * Real.besselI μ y) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ hu₂'v₂_eq y, integral_add hsub hM0,
      integral_sub (hM2.const_mul (p ^ 2)) (hM1.const_mul (3 * p)),
      integral_const_mul, integral_const_mul]; simp only [pow_zero, pow_one, mul_one]
  linarith

private lemma sinh_mul_besselM_zero_eq {μ : ℝ} (hμ : 0 < μ) {θ : ℝ} (hθ : 0 < θ) :
    Real.sinh θ * (∫ y in Ioi 0, Real.exp (-(Real.cosh θ * y)) * Real.besselI μ y) =
      Real.exp (-μ * θ) := by
  have hμ0 : -1 / 2 ≤ μ := by linarith
  let M : ℕ → ℝ → ℝ := fun k p ↦ ∫ y in Ioi 0, Real.exp (-(p * y)) * y ^ k * Real.besselI μ y
  have hM0_eq (p : ℝ) : M 0 p = ∫ y in Ioi 0, Real.exp (-(p * y)) * Real.besselI μ y := by simp [M]
  let u : ℝ → ℝ := fun t ↦ Real.sinh t * M 0 (Real.cosh t)
  let u' : ℝ → ℝ := fun t ↦ Real.cosh t * M 0 (Real.cosh t) - Real.sinh t ^ 2 * M 1 (Real.cosh t)
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t := fun t (ht : 0 < t) ↦
    ((Real.hasDerivAt_sinh t).mul ((hasDerivAt_laplace_bessel_pow hμ0
      (Real.one_lt_cosh.mpr ht.ne') 0).comp t (Real.hasDerivAt_cosh t))).congr_deriv
      (by dsimp [u']; ring)
  have hu' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u' (μ ^ 2 * u t) t := fun t (ht : 0 < t) ↦ by
    have hp := Real.one_lt_cosh.mpr ht.ne'
    have hM0 : HasDerivAt (fun t ↦ M 0 (Real.cosh t))
        ((-M 1 (Real.cosh t)) * Real.sinh t) t := by
      dsimp only [M]
      refine ((hasDerivAt_laplace_bessel_pow hμ0 hp 0).comp t
        (Real.hasDerivAt_cosh t)).congr_deriv ?_
      simp [zero_add]
    have hM1 : HasDerivAt (fun t ↦ M 1 (Real.cosh t))
        ((-M 2 (Real.cosh t)) * Real.sinh t) t := by
      dsimp only [M]
      refine ((hasDerivAt_laplace_bessel_pow hμ0 hp 1).comp t
        (Real.hasDerivAt_cosh t)).congr_deriv ?_
      simp [one_add_one_eq_two]
    have hsq : HasDerivAt (fun x ↦ Real.sinh x ^ 2) (2 * Real.sinh t * Real.cosh t) t :=
      ((Real.hasDerivAt_sinh t).pow 2).congr_deriv (by simp)
    have hode : (Real.cosh t ^ 2 - 1) * M 2 (Real.cosh t) -
        3 * Real.cosh t * M 1 (Real.cosh t) + (1 - μ ^ 2) * M 0 (Real.cosh t) = 0 := by
      dsimp only [M]; simp_rw [pow_zero, pow_one, mul_one]; exact besselM_ode hμ hp
    have hsh : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    have hmul : Real.sinh t * (Real.sinh t ^ 2 * M 2 (Real.cosh t) -
        3 * Real.cosh t * M 1 (Real.cosh t) + (1 - μ ^ 2) * M 0 (Real.cosh t)) = 0 := by
      rw [hsh, hode, mul_zero]
    refine (((Real.hasDerivAt_cosh t).mul hM0).sub (hsq.mul hM1)).congr_deriv ?_
    rw [← sub_eq_zero]; dsimp only [u]
    calc _ = Real.sinh t * (Real.sinh t ^ 2 * M 2 (Real.cosh t) -
          3 * Real.cosh t * M 1 (Real.cosh t) + (1 - μ ^ 2) * M 0 (Real.cosh t)) := by ring
      _ = 0 := hmul
  have hw_const (σ : ℝ) (hσ : σ ^ 2 = 1) :
      ∀ t ∈ Ioi (0 : ℝ), Real.exp (σ * μ * t) * (u' t - σ * μ * u t) =
        Real.exp (σ * μ * 1) * (u' 1 - σ * μ * u 1) := by
    have hhas : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun t ↦ Real.exp (σ * μ * t) * (u' t - σ * μ * u t)) 0 t := fun t ht ↦ by
      refine ((((hasDerivAt_id t).const_mul (σ * μ)).exp).mul
        ((hu' t ht).sub ((hu t ht).const_mul (σ * μ)))).congr_deriv ?_
      simp only [Pi.sub_apply, id_eq]
      rw [show Real.exp (σ * μ * t) * (σ * μ * 1) * (u' t - σ * μ * u t) +
          Real.exp (σ * μ * t) * (μ ^ 2 * u t - σ * μ * u' t) =
        (1 - σ ^ 2) * μ ^ 2 * Real.exp (σ * μ * t) * u t by ring, hσ]; ring
    exact fun t ht ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx ↦ (hhas x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hhas x hx).deriv) ht one_pos
  let A : ℝ := Real.exp (-μ) * (u' 1 + μ * u 1)
  let B : ℝ := Real.exp μ * (u' 1 - μ * u 1)
  have hu_comb : ∀ t ∈ Ioi (0 : ℝ), 2 * μ * u t = A * Real.exp (μ * t) - B * Real.exp (-μ * t) := by
    intro t ht
    have h1 := congr_arg (Real.exp (μ * t) * ·) (hw_const (-1) (by norm_num) t ht)
    have h2 := congr_arg (Real.exp (-μ * t) * ·) (hw_const 1 (by norm_num) t ht)
    have he1 : Real.exp (μ * t) * Real.exp (-1 * μ * t) = 1 := by
      rw [← Real.exp_add, show μ * t + -1 * μ * t = 0 by ring, Real.exp_zero]
    have he2 : Real.exp (-μ * t) * Real.exp (1 * μ * t) = 1 := by
      rw [← Real.exp_add, show -μ * t + 1 * μ * t = 0 by ring, Real.exp_zero]
    rw [← mul_assoc, he1, one_mul, show (-1 * μ * 1 : ℝ) = -μ by ring] at h1
    rw [← mul_assoc, he2, one_mul, show (1 * μ * 1 : ℝ) = μ by ring] at h2
    dsimp [A, B]
    have h1' : u' t + μ * u t = Real.exp (-μ) * (u' 1 + μ * u 1) * Real.exp (μ * t) := by
      calc u' t + μ * u t = u' t - -1 * μ * u t := by ring
        _ = _ := by rw [h1]; ring
    have h2' : u' t - μ * u t = Real.exp μ * (u' 1 - μ * u 1) * Real.exp (-μ * t) := by
      calc u' t - μ * u t = u' t - 1 * μ * u t := by ring
        _ = _ := by rw [h2]; ring
    linarith
  have hcosh_atTop : Tendsto Real.cosh atTop atTop :=
    tendsto_atTop_mono (fun t ↦ by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)])
      (Real.tendsto_exp_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (μ * t) * u t) atTop (𝓝 1) := by
    have he2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have hpow2 (t : ℝ) : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpref1 : Tendsto (fun t : ℝ ↦ Real.sinh t / Real.cosh t) atTop (𝓝 1) :=
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub he2).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add he2) (by norm_num)).congr fun t ↦ by
          dsimp only [Pi.div_apply, Pi.sub_apply, Pi.add_apply]
          rw [Real.sinh_eq, Real.cosh_eq, hpow2, Real.exp_neg]
          field_simp [(Real.exp_pos t).ne']).trans (by norm_num)
    have hbase : Tendsto (fun t : ℝ ↦ Real.exp t / (2 * Real.cosh t)) atTop (𝓝 1) :=
      ((((tendsto_const_nhds (x := (1 : ℝ))).add he2).inv₀ (by norm_num)).congr fun t ↦ by
          rw [Real.cosh_eq, hpow2, Real.exp_neg]
          field_simp [(Real.exp_pos t).ne']).trans (by norm_num)
    have hpref2 : Tendsto (fun t : ℝ ↦ (Real.exp t / (2 * Real.cosh t)) ^ μ) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 μ (Or.inl one_ne_zero)).tendsto.comp hbase
    let g : ℝ → ℝ → ℝ := fun t z ↦
      Real.exp (-z) * ((2 * Real.cosh t) ^ μ * Real.besselI μ (z / Real.cosh t))
    have hu_eq (t : ℝ) : Real.exp (μ * t) * u t =
        (Real.sinh t / Real.cosh t) * (Real.exp t / (2 * Real.cosh t)) ^ μ *
          ∫ z in Ioi 0, g t z := by
      have hcp := Real.cosh_pos t
      have hch := integral_comp_mul_left_Ioi
        (fun z ↦ Real.exp (-z) * Real.besselI μ (z / Real.cosh t)) 0 hcp
      simp only [mul_zero, smul_eq_mul] at hch
      have hch' : M 0 (Real.cosh t) = (Real.cosh t)⁻¹ *
          ∫ z in Ioi 0, Real.exp (-z) * Real.besselI μ (z / Real.cosh t) := by
        rw [← hch, hM0_eq]; exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
          rw [mul_div_cancel_left₀ _ hcp.ne']
      have hint : (2 * Real.cosh t) ^ μ *
          ∫ z in Ioi 0, Real.exp (-z) * Real.besselI μ (z / Real.cosh t) = ∫ z in Ioi 0, g t z := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
          dsimp [g]; ring
      have hrp : Real.exp (μ * t) =
          (Real.exp t / (2 * Real.cosh t)) ^ μ * (2 * Real.cosh t) ^ μ := by
        rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_cancel₀ _ (by positivity),
          ← Real.exp_mul, mul_comm]
      dsimp [u]; rw [hch', hrp, ← hint, div_eq_mul_inv]; ring
    obtain ⟨C, _, hbd⟩ := besselI_le_rpow_mul_exp hμ0
    let bound : ℝ → ℝ := fun z ↦ C * 2 ^ μ * (Real.exp (-(1 / 2 * z)) * z ^ ((μ + 1) - 1))
    have hg_meas : ∀ᶠ t in atTop, AEStronglyMeasurable (g t) (volume.restrict (Ioi 0)) :=
      Eventually.of_forall fun t ↦ ((Real.continuous_exp.comp continuous_neg).measurable.mul
        (measurable_const.mul (Real.measurable_besselI.comp (measurable_const.prodMk
          (measurable_id.div_const (Real.cosh t)))))).aestronglyMeasurable
    have hg_bd : ∀ᶠ t in atTop, ∀ᵐ z ∂(volume.restrict (Ioi 0)), ‖g t z‖ ≤ bound z := by
      filter_upwards [hcosh_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with t hct
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      have hzct : 0 < z / Real.cosh t := div_pos hz (by linarith)
      have hexp : Real.exp (-z) * Real.exp (z / Real.cosh t) ≤ Real.exp (-(1 / 2 * z)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
          have : z / Real.cosh t ≤ z / 2 := div_le_div_of_nonneg_left hz.le two_pos hct; linarith)
      have hpow : (2 * Real.cosh t) ^ μ * (z / Real.cosh t) ^ μ = 2 ^ μ * z ^ μ := by
        have hcp := Real.cosh_pos t
        rw [Real.mul_rpow zero_le_two hcp.le, Real.div_rpow hz.le hcp.le]
        field_simp [(Real.rpow_pos_of_pos hcp μ).ne']
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.rpow_nonneg (by linarith) _) (hbd _ hzct).1))]
      calc g t z ≤ Real.exp (-z) * ((2 * Real.cosh t) ^ μ *
            (C * (z / Real.cosh t) ^ μ * Real.exp (z / Real.cosh t))) := by
            dsimp [g]; gcongr; exact (hbd _ hzct).2
        _ = C * ((2 * Real.cosh t) ^ μ * (z / Real.cosh t) ^ μ) *
              (Real.exp (-z) * Real.exp (z / Real.cosh t)) := by ring
        _ ≤ C * (2 ^ μ * z ^ μ) * Real.exp (-(1 / 2 * z)) := by rw [hpow]; gcongr
        _ = bound z := by dsimp [bound]; rw [show μ + 1 - 1 = μ by ring]; ring
    have hg_pt : ∀ᵐ z ∂(volume.restrict (Ioi 0)),
        Tendsto (fun t ↦ g t z) atTop (𝓝 (Real.exp (-z) * z ^ μ * (Real.Gamma (μ + 1))⁻¹)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      have hz_div : Tendsto (fun t : ℝ ↦ z / Real.cosh t) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.div_atTop hcosh_atTop)
          (Eventually.of_forall fun t ↦ div_pos hz (Real.cosh_pos t))
      have heq (t : ℝ) : g t z = Real.exp (-z) * z ^ μ *
          (((z / Real.cosh t) / 2) ^ (-μ) * Real.besselI μ (z / Real.cosh t)) := by
        have hcp := Real.cosh_pos t; have hpos : 0 < (z / Real.cosh t) / 2 := by positivity
        have h1 : (2 * Real.cosh t) ^ μ = z ^ μ * ((z / Real.cosh t) / 2) ^ (-μ) := by
          rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, inv_div,
            show 2 / (z / Real.cosh t) = (2 * Real.cosh t) / z by field_simp [hz.ne'],
            Real.div_rpow (by positivity) hz.le]
          field_simp [(Real.rpow_pos_of_pos hz μ).ne']
        dsimp [g]; rw [h1]; ring
      simp_rw [heq]
      exact ((Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero μ).comp hz_div).const_mul _
    have ht := tendsto_integral_filter_of_dominated_convergence bound hg_meas hg_bd
      ((integrableOn_exp_neg_mul_rpow (by norm_num) (by linarith)).const_mul (C * 2 ^ μ)) hg_pt
    have hgam : ∫ z in Ioi 0, Real.exp (-z) * z ^ μ * (Real.Gamma (μ + 1))⁻¹ = 1 := by
      rw [integral_mul_const, show (fun z : ℝ ↦ Real.exp (-z) * z ^ μ) =
          fun z ↦ Real.exp (-z) * z ^ (μ + 1 - 1) by ext z; ring_nf,
        ← Real.Gamma_eq_integral (by linarith)]
      exact mul_inv_cancel₀ (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hint_lim : Tendsto (fun t : ℝ ↦ ∫ z in Ioi 0, g t z) atTop (𝓝 1) := by
      rwa [hgam] at ht
    have hprod := (hpref1.mul hpref2).mul hint_lim
    rw [one_mul, one_mul] at hprod; exact hprod.congr fun t ↦ (hu_eq t).symm
  have he2μ : Tendsto (fun t : ℝ ↦ Real.exp (-2 * μ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hA : A = 0 := by
    have hev : ∀ᶠ t in atTop, A - B * Real.exp (-2 * μ * t) =
        2 * μ * Real.exp (-2 * μ * t) * (Real.exp (μ * t) * u t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h1 := congr_arg (Real.exp (-μ * t) * ·) (hu_comb t ht)
      rw [mul_sub, mul_left_comm (Real.exp (-μ * t)) A, mul_left_comm (Real.exp (-μ * t)) B,
        show Real.exp (-μ * t) * Real.exp (μ * t) = 1 by rw [← Real.exp_add]; simp,
        show Real.exp (-μ * t) * Real.exp (-μ * t) = Real.exp (-2 * μ * t) by
          rw [← Real.exp_add]; congr 1; ring, mul_one] at h1
      rw [← h1, show Real.exp (-μ * t) = Real.exp (-2 * μ * t) * Real.exp (μ * t) by
        rw [← Real.exp_add]; congr 1; ring]
      ring
    exact tendsto_nhds_unique (by simpa using tendsto_const_nhds.sub (he2μ.const_mul B))
      (((he2μ.const_mul (2 * μ)).mul hlim).congr' (hev.mono fun _ h ↦ h.symm) |>.trans
        (by simp))
  have hB : -B = 2 * μ := by
    have hev : ∀ᶠ t in atTop, 2 * μ * (Real.exp (μ * t) * u t) = -B := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h1 := hu_comb t ht; rw [hA, zero_mul, zero_sub] at h1
      have he : Real.exp (μ * t) * Real.exp (-μ * t) = 1 := by rw [← Real.exp_add]; simp
      rw [show 2 * μ * (Real.exp (μ * t) * u t) = Real.exp (μ * t) * (2 * μ * u t) by ring, h1,
        mul_neg, ← mul_assoc, mul_comm (Real.exp (μ * t)) B, mul_assoc B, he, mul_one]
    exact tendsto_nhds_unique tendsto_const_nhds
      ((hlim.const_mul (2 * μ)).congr' hev |>.trans (by simp))
  have hfinal := hu_comb θ hθ
  rw [hA, zero_mul, zero_sub, ← neg_mul, hB] at hfinal
  dsimp [u] at hfinal; rw [← hM0_eq]; exact mul_left_cancel₀ (by positivity : 2 * μ ≠ 0) hfinal

/-- Laplace transform of $(\mu / x) e^{-x/2} I_\mu(x/2)$ for $\mu > 0$ and $s \ge 0$. -/
theorem laplace_besselI_mu {μ s : ℝ} (hμ : 0 < μ) (hs : 0 ≤ s) :
    ∫ x in Ioi 0, Real.exp (-(s * x)) * ((μ / x) * Real.exp (-(x / 2)) * Real.besselI μ (x / 2)) =
      (Real.sqrt (1 + s) - Real.sqrt s) ^ (2 * μ) := by
  have hμ0 : -1 / 2 ≤ μ := by linarith
  let G : ℝ → ℝ := fun p ↦ μ * ∫ y in Ioi 0, Real.exp (-(p * y)) * y ^ (-1 : ℝ) * Real.besselI μ y
  let Q : ℝ → ℝ := fun p ↦ (p - Real.sqrt (p ^ 2 - 1)) ^ μ
  have hG_pos (s' : ℝ) : G (2 * s' + 1) = ∫ x in Ioi 0, Real.exp (-(s' * x)) *
      ((μ / x) * Real.exp (-(x / 2)) * Real.besselI μ (x / 2)) := by
    have hch := integral_comp_mul_left_Ioi
      (fun y ↦ Real.exp (-((2 * s' + 1) * y)) * ((μ / (2 * y)) * Real.besselI μ y))
      0 (by norm_num : (0 : ℝ) < 1 / 2)
    simp only [mul_zero, one_div, smul_eq_mul, inv_inv] at hch
    have hch' : ∫ x in Ioi 0, Real.exp (-(s' * x)) *
          ((μ / x) * Real.exp (-(x / 2)) * Real.besselI μ (x / 2)) =
        2 * ∫ y in Ioi 0, Real.exp (-((2 * s' + 1) * y)) * ((μ / (2 * y)) * Real.besselI μ y) := by
      rw [← hch]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        have hexp : Real.exp (-(s' * x)) * Real.exp (-(x / 2)) =
            Real.exp (-((2 * s' + 1) * (2⁻¹ * x))) := by rw [← Real.exp_add]; congr 1; ring
        rw [← hexp, show 2 * (2⁻¹ * x) = x by ring, ← div_eq_inv_mul]; ring
    dsimp [G]; rw [hch', ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ by
      rw [Real.rpow_neg_one]; field_simp [hy.ne']
  have hQ_pos (s' : ℝ) (hs' : 0 ≤ s') :
      Q (2 * s' + 1) = (Real.sqrt (1 + s') - Real.sqrt s') ^ (2 * μ) := by
    have hsq : Real.sqrt ((2 * s' + 1) ^ 2 - 1) = 2 * Real.sqrt (1 + s') * Real.sqrt s' := by
      rw [show (2 * s' + 1) ^ 2 - 1 = 2 ^ 2 * ((1 + s') * s') by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, Real.sqrt_mul (by linarith)]; ring
    have hq : 2 * s' + 1 - Real.sqrt ((2 * s' + 1) ^ 2 - 1) =
        (Real.sqrt (1 + s') - Real.sqrt s') ^ 2 := by
      rw [hsq]; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + s'), Real.sq_sqrt hs']
    dsimp [Q]; rw [hq, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))), Nat.cast_ofNat, mul_comm]
  have hGQ : ∀ p ∈ Ioi (1 : ℝ), G p = Q p := by
    have hQ_deriv : ∀ p : ℝ, 1 < p → HasDerivAt Q (-μ * (Q p / Real.sqrt (p ^ 2 - 1))) p := by
      intro p hp; have hp2 : 0 < p ^ 2 - 1 := by nlinarith
      have hs_d : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - 1))
          (p / Real.sqrt (p ^ 2 - 1)) p := by
        refine (HasDerivAt.sqrt ((hasDerivAt_pow 2 p).sub_const 1) hp2.ne').congr_deriv ?_
        norm_num; field_simp [(Real.sqrt_pos.mpr hp2).ne']
      have hq_pos : 0 < p - Real.sqrt (p ^ 2 - 1) := by
        rw [← Real.add_sqrt_self_sq_sub_one_inv hp.le]; positivity
      have hq_d : HasDerivAt (fun x : ℝ ↦ x - Real.sqrt (x ^ 2 - 1))
          (-(p - Real.sqrt (p ^ 2 - 1)) / Real.sqrt (p ^ 2 - 1)) p := by
        refine ((hasDerivAt_id p).sub hs_d).congr_deriv ?_
        have hsq := Real.sq_sqrt hp2.le; field_simp [(Real.sqrt_pos.mpr hp2).ne']; linarith [hsq]
      refine ((Real.hasDerivAt_rpow_const (p := μ) (Or.inl hq_pos.ne')).comp p hq_d).congr_deriv ?_
      have hmul : (p - Real.sqrt (p ^ 2 - 1)) ^ (μ - 1) * (p - Real.sqrt (p ^ 2 - 1)) = Q p := by
        dsimp [Q]; rw [← Real.rpow_add_one hq_pos.ne', sub_add_cancel]
      rw [show μ * (p - Real.sqrt (p ^ 2 - 1)) ^ (μ - 1) *
          (-(p - Real.sqrt (p ^ 2 - 1)) / Real.sqrt (p ^ 2 - 1)) =
        -μ * ((p - Real.sqrt (p ^ 2 - 1)) ^ (μ - 1) * (p - Real.sqrt (p ^ 2 - 1)) /
          Real.sqrt (p ^ 2 - 1)) by ring, hmul]
    have hG_deriv : ∀ p : ℝ, 1 < p → HasDerivAt G (-μ * (Q p / Real.sqrt (p ^ 2 - 1))) p := by
      intro p hp; have hp2 : 0 < p ^ 2 - 1 := by nlinarith
      have hG_d : HasDerivAt G (-(μ * ∫ y in Ioi 0, Real.exp (-(p * y)) * Real.besselI μ y)) p := by
        simpa [G, neg_add_cancel, Real.rpow_zero, mul_one, mul_neg] using
          (hasDerivAt_laplace_bessel_rpow hμ0 (r := -1) (by linarith) hp).const_mul μ
      have har : 0 < Real.arcosh p := lt_of_le_of_ne (Real.arcosh_nonneg hp.le) fun h ↦ by
        have := congr_arg Real.cosh h; rw [Real.cosh_arcosh hp.le, Real.cosh_zero] at this; linarith
      have hsin := sinh_mul_besselM_zero_eq hμ har
      rw [Real.cosh_arcosh hp.le, Real.sinh_arcosh hp.le] at hsin
      have hval : Q p = Real.exp (-μ * Real.arcosh p) := by
        dsimp [Q]; rw [show -μ * Real.arcosh p = -(Real.arcosh p) * μ by ring, Real.exp_mul,
          Real.exp_neg, Real.exp_arcosh hp.le, Real.add_sqrt_self_sq_sub_one_inv hp.le]
      have hM_eq : ∫ y in Ioi 0, Real.exp (-(p * y)) * Real.besselI μ y =
          Q p / Real.sqrt (p ^ 2 - 1) := by
        rw [hval, ← hsin, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hp2).ne']
      refine hG_d.congr_deriv ?_; rw [hM_eq]; ring
    have hG_lim : Tendsto G atTop (𝓝 0) := by
      obtain ⟨C, _, hbd⟩ := besselI_le_rpow_mul_exp hμ0
      let bound : ℝ → ℝ := fun y ↦ C * (Real.exp (-y) * y ^ (μ - 1))
      have hb_int : IntegrableOn bound (Ioi 0) :=
        IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_rpow one_pos hμ).const_mul C)
          (fun y _ ↦ by dsimp [bound]; rw [one_mul]) measurableSet_Ioi
      have hf_bd : ∀ᶠ p in atTop, ∀ᵐ y ∂(volume.restrict (Ioi 0)),
          ‖Real.exp (-(p * y)) * y ^ (-1 : ℝ) * Real.besselI μ y‖ ≤ bound y := by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
        have hexp : Real.exp (-(p * y)) * Real.exp y ≤ Real.exp (-y) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        have hpow : y ^ (-1 : ℝ) * y ^ μ = y ^ (μ - 1) := by
          rw [← Real.rpow_add hy]; congr 1; ring
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg hy.le _)) (hbd y hy).1)]
        calc Real.exp (-(p * y)) * y ^ (-1 : ℝ) * Real.besselI μ y
            ≤ Real.exp (-(p * y)) * y ^ (-1 : ℝ) * (C * y ^ μ * Real.exp y) := by
              gcongr; exact (hbd y hy).2
          _ = C * ((Real.exp (-(p * y)) * Real.exp y) * (y ^ (-1 : ℝ) * y ^ μ)) := by ring
          _ ≤ C * (Real.exp (-y) * y ^ (μ - 1)) := by rw [hpow]; gcongr
      have hf_pt : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
          Tendsto (fun p ↦ Real.exp (-(p * y)) * y ^ (-1 : ℝ) * Real.besselI μ y) atTop (𝓝 0) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
        have he : Tendsto (fun p : ℝ ↦ Real.exp (-(p * y))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hy))
        simpa using (he.mul_const (y ^ (-1 : ℝ))).mul_const (Real.besselI μ y)
      simpa [G] using (tendsto_integral_filter_of_dominated_convergence bound
        (Eventually.of_forall fun p ↦ aesm_exp_rpow_besselI μ (-1) p)
        hf_bd hb_int hf_pt).const_mul μ
    have hQ_lim : Tendsto Q atTop (𝓝 0) := by
      have hbase : Tendsto (fun p : ℝ ↦ p - Real.sqrt (p ^ 2 - 1)) atTop (𝓝 0) :=
        (tendsto_id.atTop_add_nonneg fun p ↦ Real.sqrt_nonneg (p ^ 2 - 1)).inv_tendsto_atTop.congr'
          ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ Real.add_sqrt_self_sq_sub_one_inv hp)
      simpa [Q, Function.comp_def, Real.zero_rpow hμ.ne'] using
        (Real.continuousAt_rpow_const 0 μ (Or.inr hμ.le)).tendsto.comp hbase
    intro p hp
    have hconst : ∀ q ∈ Ioi (1 : ℝ), G q - Q q = G p - Q p := fun q hq ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun x (hx : 1 < x) ↦
          ((hG_deriv x hx).sub (hQ_deriv x hx)).differentiableAt.differentiableWithinAt)
        (fun x (hx : 1 < x) ↦
          ((hG_deriv x hx).sub (hQ_deriv x hx)).congr_deriv (sub_self _) |>.deriv)
        hq hp
    have h0 : G p - Q p = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr' ((eventually_gt_atTop 1).mono fun q hq ↦ (hconst q hq).symm))
      (by simpa using hG_lim.sub hQ_lim)
    linarith
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · let f : ℝ → ℝ := fun x ↦ (μ / x) * Real.exp (-(x / 2)) * Real.besselI μ (x / 2)
    let sn : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hsn_pos (n : ℕ) : 0 < sn n := by positivity
    have hsn_lim : Tendsto sn atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hf_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      exact mul_nonneg (mul_nonneg (div_nonneg hμ.le hx.le) (Real.exp_pos _).le)
        (Real.besselI_pos (by linarith) (half_pos hx)).le
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
      (((measurable_const.div measurable_id).mul
        (Real.continuous_exp.comp (continuous_id.div_const 2).neg).measurable).mul
        (Real.measurable_besselI.comp (measurable_const.prodMk
          (measurable_id.div_const 2)))).aestronglyMeasurable
    let fn : ℕ → ℝ → ENNReal := fun n x ↦ ENNReal.ofReal (Real.exp (-(sn n * x)) * f x)
    have hfn_meas (n : ℕ) : AEMeasurable (fn n) (volume.restrict (Ioi 0)) :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable
        ).mul hf_meas).aemeasurable.ennreal_ofReal
    have hfn_mono : ∀ᵐ x ∂(volume.restrict (Ioi 0)), Monotone fun n ↦ fn n x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) n m hnm
      refine ENNReal.ofReal_le_ofReal ?_
      have hfx : 0 ≤ f x := mul_nonneg (mul_nonneg (div_nonneg hμ.le hx.le) (Real.exp_pos _).le)
        (Real.besselI_pos (by linarith) (half_pos hx)).le
      have hsn_anti : sn m ≤ sn n := inv_anti₀ (by positivity) (by gcongr)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hfx
    have hfn_pt : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
        Tendsto (fun n ↦ fn n x) atTop (𝓝 (ENNReal.ofReal (f x))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      refine ENNReal.tendsto_ofReal ?_
      have he : Tendsto (fun n : ℕ ↦ Real.exp (-(sn n * x))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using ((by fun_prop : Continuous fun r : ℝ ↦
          Real.exp (-(r * x))).tendsto 0).comp hsn_lim
      simpa using he.mul_const (f x)
    have hlin_eq (n : ℕ) : ∫⁻ x in Ioi 0, fn n x =
        ENNReal.ofReal ((Real.sqrt (1 + sn n) - Real.sqrt (sn n)) ^ (2 * μ)) := by
      have hi : IntegrableOn (fun x ↦ Real.exp (-(sn n * x)) * f x) (Ioi 0) := by
        have hi0 := integrableOn_exp_neg_mul_rpow_besselI hμ0 (r := -1) (by linarith)
          (p := 2 * sn n + 1) (by linarith [hsn_pos n])
        have hi1 := ((integrableOn_Ioi_comp_mul_left_iff
          (fun y ↦ Real.exp (-((2 * sn n + 1) * y)) * y ^ (-1 : ℝ) * Real.besselI μ y)
          0 (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by simpa using hi0)).const_mul (μ / 2)
        refine IntegrableOn.congr_fun hi1 (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
        have hexp : Real.exp (-((2 * sn n + 1) * (1 / 2 * x))) =
            Real.exp (-(sn n * x)) * Real.exp (-(x / 2)) := by rw [← Real.exp_add]; congr 1; ring
        dsimp only [f]; rw [hexp, Real.rpow_neg_one]; field_simp [hx.ne']
      rw [← ofReal_integral_eq_lintegral_ofReal hi (hf_nn.mono fun _ hx ↦
        mul_nonneg (Real.exp_pos _).le hx), ← hG_pos (sn n),
        hGQ (2 * sn n + 1) (mem_Ioi.mpr (by linarith [hsn_pos n])), hQ_pos (sn n) (hsn_pos n).le]
    have hrhs_lim : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((Real.sqrt (1 + sn n) - Real.sqrt (sn n)) ^ (2 * μ)))
        atTop (𝓝 (ENNReal.ofReal 1)) := by
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + sn n)) atTop (𝓝 (Real.sqrt (1 + 0))) :=
        ((by fun_prop : Continuous fun y : ℝ ↦ Real.sqrt (1 + y)).tendsto 0).comp hsn_lim
      have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (sn n)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hsn_lim
      simpa [Function.comp_def] using
        (Real.continuousAt_rpow_const 1 (2 * μ) (Or.inl one_ne_zero)).tendsto.comp
          (by simpa using h1.sub h2)
    have hlin_val : ∫⁻ x in Ioi 0, ENNReal.ofReal (f x) = ENNReal.ofReal 1 :=
      tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone hfn_meas hfn_mono hfn_pt)
        (hrhs_lim.congr fun n ↦ (hlin_eq n).symm)
    have hint_eq := integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas
    rw [hlin_val, ENNReal.toReal_ofReal zero_le_one] at hint_eq; simpa using hint_eq
  · rw [← hG_pos s, hGQ (2 * s + 1) (mem_Ioi.mpr (by linarith)), hQ_pos s hs_pos.le]

/-- Unit-mass normalization $\int_0^\infty (\mu / x) e^{-x/2} I_\mu(x/2)\,dx = 1$ for $\mu > 0$. -/
theorem integral_besselI_mu_eq_one {μ : ℝ} (hμ : 0 < μ) :
    ∫ x in Ioi 0, (μ / x) * Real.exp (-(x / 2)) * Real.besselI μ (x / 2) = 1 := by
  simpa using laplace_besselI_mu hμ le_rfl

end

end Papers.arxiv_2609_22952
