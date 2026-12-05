module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2611_12688.Defs

import PaperLib.Analysis.Asymptotics.SectorCauchy
import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2611_12688.CoeffBounds
import Papers.arxiv_2611_12688.ExactSolutions
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.HyperterminantsAndStokes
import Papers.arxiv_2611_12688.RemainderAndStokes
import Papers.arxiv_2611_12688.StokesConnection
import Papers.arxiv_2611_12688.StokesMonodromy

/-!
# Cauchy–Heine Integral Representations (`\eqref{MB}`)

This module formalizes §8 Cauchy–Heine integral representations `\eqref{MB}` for $y_E$ and
$y_\theta$ on the cut plane $\mathbb{C} \setminus (-\infty, 0]$ (`cauchyHeineE`,
`cauchyHeineTheta`, `ySolE_eq_cauchyHeine`, `ySolTheta_eq_cauchyHeine`).
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

/-! ### §8 Cauchy–Heine Integral Representations (`\eqref{MB}`) -/

section CauchyHeine

/-- The Cauchy–Heine integral representation `\eqref{MB}` for $y_E(z)$ on
$\{z \in \mathbb{C} \setminus (-\infty, 0] \mid 0 < |z| < R\}$:
$$K(q) \int_0^R \frac{\kappa_E(q^2 t)\, u(-t)}{z + t}\,dt
  + \frac{1}{2\pi i} \oint_{|t|=R} \frac{y_E(t)}{t - z}\,dt.$$ -/
noncomputable def cauchyHeineE (q : ℝ) (a b : ℕ → ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  stokesMult (q : ℂ) a b *
      (∫ t in Set.Ioo (0 : ℝ) R,
        kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))) +
    (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), ySolE q a b t / (t - z))

/-- Defining formula for `cauchyHeineE`. -/
theorem cauchyHeineE_def (q : ℝ) (a b : ℕ → ℂ) (R : ℝ) (z : ℂ) :
    cauchyHeineE q a b R z =
      stokesMult (q : ℂ) a b *
          (∫ t in Set.Ioo (0 : ℝ) R,
            kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))) +
        (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), ySolE q a b t / (t - z)) := by
  unfold cauchyHeineE; rfl

/-- The Cauchy–Heine integral representation `\eqref{MB}` for $y_\theta(z)$ on
$\{z \in \mathbb{C} \setminus (-\infty, 0] \mid 0 < |z| < R\}$:
$$K(q) \int_0^R \frac{\kappa_\theta(q^2 t)\, u(-t)}{z + t}\,dt
  + \frac{1}{2\pi i} \oint_{|t|=R} \frac{y_\theta(t)}{t - z}\,dt.$$ -/
noncomputable def cauchyHeineTheta (q : ℝ) (a b : ℕ → ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  stokesMult (q : ℂ) a b *
      (∫ t in Set.Ioo (0 : ℝ) R,
        kappaTheta q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))) +
    (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), ySolTheta q a b t / (t - z))

/-- Defining formula for `cauchyHeineTheta`. -/
theorem cauchyHeineTheta_def (q : ℝ) (a b : ℕ → ℂ) (R : ℝ) (z : ℂ) :
    cauchyHeineTheta q a b R z =
      stokesMult (q : ℂ) a b *
          (∫ t in Set.Ioo (0 : ℝ) R,
            kappaTheta q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))) +
        (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), ySolTheta q a b t / (t - z)) := by
  unfold cauchyHeineTheta; rfl

private lemma abs_arg_lt_pi_of_slitPlane_ch {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    |z.arg| < Real.pi := by
  rw [Complex.mem_slitPlane_iff_arg] at hz
  exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) hz.1⟩

private lemma exp_mem_openSector_of_im_lt_ch {θ : ℝ} {w : ℂ} (hw : |w.im| < θ) :
    Complex.exp w ∈ Complex.openSector θ := by
  have hsplit : Complex.exp w =
      ((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [Complex.exp_add, Complex.ofReal_exp]
  rw [hsplit]
  exact (Complex.ofReal_mul_mem_openSector_iff (Real.exp_pos w.re)).mpr
    (Complex.exp_mul_I_mem_openSector hw)

private lemma ray_sub_z_lower_bound {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε < (Real.pi - |z.arg|) / 2)
    (s : ℝ) (hs : |s| = 1) (x : ℝ) :
    ‖z‖ * Real.sin ((Real.pi - |z.arg|) / 4) ≤
      ‖Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I) - z‖ := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  set δ_z : ℝ := (Real.pi - |z.arg|) / 2
  have harg_lt : |z.arg| < Real.pi := abs_arg_lt_pi_of_slitPlane_ch hz
  have hδ0 : 0 < δ_z := half_pos (sub_pos.mpr harg_lt)
  have hδ : δ_z < Real.pi := by
    have : 0 ≤ |z.arg| := abs_nonneg _
    dsimp [δ_z]; linarith
  let u : ℂ := Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I)
  have hu_neg : -u = ((Real.exp x : ℝ) : ℂ) * Complex.exp (((-s * ε : ℝ) : ℂ) * Complex.I) := by
    have hs_cases : s = 1 ∨ s = -1 := abs_eq zero_le_one |>.mp hs
    have hpi : Complex.exp (((-s * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
      rcases hs_cases with rfl | rfl
      · simp [neg_mul]
      · simp
    dsimp [u]
    calc -Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I)
        = Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-s * Real.pi : ℝ) : ℂ) * Complex.I) := by rw [hpi]; ring
      _ = Complex.exp ((x : ℂ) + (((-s * ε : ℝ) : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
      _ = ((Real.exp x : ℝ) : ℂ) * Complex.exp (((-s * ε : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.exp_add, Complex.ofReal_exp]
  have hz_polar : z = ((‖z‖ : ℝ) : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have hmem : (-u / z) ∈ Complex.openSector (Real.pi - δ_z) := by
    have hdiv : -u / z = ((Real.exp x / ‖z‖ : ℝ) : ℂ) *
        Complex.exp (((-s * ε - z.arg : ℝ) : ℂ) * Complex.I) := by
      rw [hu_neg]
      conv_lhs => rhs; rw [hz_polar]
      rw [div_eq_mul_inv, mul_inv, ← Complex.exp_neg, Complex.ofReal_div, div_eq_mul_inv]
      calc (Real.exp x : ℂ) * Complex.exp (((-s * ε : ℝ) : ℂ) * Complex.I) *
            ((‖z‖ : ℂ)⁻¹ * Complex.exp (-((z.arg : ℂ) * Complex.I)))
          = (Real.exp x : ℂ) * (‖z‖ : ℂ)⁻¹ *
              (Complex.exp (((-s * ε : ℝ) : ℂ) * Complex.I) *
                Complex.exp (-((z.arg : ℂ) * Complex.I))) := by ring
        _ = (Real.exp x : ℂ) * (‖z‖ : ℂ)⁻¹ *
              Complex.exp (((-s * ε - z.arg : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [hdiv,
      Complex.ofReal_mul_mem_openSector_iff (div_pos (Real.exp_pos x) (norm_pos_iff.mpr hz0))]
    refine Complex.exp_mul_I_mem_openSector ?_
    have hbd : |-s * ε - z.arg| ≤ ε + |z.arg| := by
      calc |-s * ε - z.arg| ≤ |-s * ε| + |z.arg| := abs_sub _ _
        _ = ε + |z.arg| := by rw [abs_mul, abs_neg, hs, one_mul, abs_of_nonneg hε0]
    have hlt : ε + |z.arg| < Real.pi - δ_z := by dsimp [δ_z] at *; linarith
    exact hbd.trans_lt hlt
  have hlow := one_add_mul_lower_bound_of_mem_openSector hδ0 hδ hmem
  have heq : ‖u - z‖ = ‖z‖ * ‖1 + (-u / z)‖ := by
    have heq' : u - z = (-z) * (1 + (-u / z)) := by field_simp [hz0]; ring
    rw [heq', norm_mul, norm_neg]
  rw [heq]
  have hsin_eq : Real.sin ((Real.pi - |z.arg|) / 4) = Real.sin (δ_z / 2) := by
    dsimp [δ_z]; ring_nf
  rw [hsin_eq]
  exact mul_le_mul_of_nonneg_left hlow (norm_nonneg z)

private lemma tendsto_sub_one_sub_exp_div_sq_ch :
    Tendsto (fun u : ℂ ↦ (1 - Complex.exp u + u) / u ^ 2) (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 1 (ε / 3), lt_min zero_lt_one (by positivity), fun u hnu hu ↦ ?_⟩
  rw [dist_zero_right] at hu
  have hu1 : ‖u‖ / (Nat.succ 3 : ℝ) ≤ 1 / 2 := by
    have : ‖u‖ ≤ 1 := (hu.trans_le (min_le_left _ _)).le
    linarith
  have hu_lt : ‖u‖ < ε / 3 := hu.trans_le (min_le_right _ _)
  have hbd := Complex.exp_bound' hu1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hbd
  have hbd' : ‖Complex.exp u - (1 + u + u ^ 2 / 2)‖ ≤ ‖u‖ ^ 3 := by
    refine hbd.trans ?_
    have : (0 : ℝ) ≤ ‖u‖ ^ 3 := pow_nonneg (norm_nonneg u) 3
    norm_num [Nat.factorial]; linarith
  have hu_ne : u ≠ 0 := mem_compl_singleton_iff.mp hnu
  have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  rw [dist_eq_norm]
  have heq : (1 - Complex.exp u + u) / u ^ 2 - (-1 / 2 : ℂ) =
      -(Complex.exp u - (1 + u + u ^ 2 / 2)) / u ^ 2 := by
    field_simp [hu_ne]; ring
  rw [heq, norm_div, norm_neg, norm_pow]
  calc ‖Complex.exp u - (1 + u + u ^ 2 / 2)‖ / ‖u‖ ^ 2
      ≤ ‖u‖ ^ 3 / ‖u‖ ^ 2 := div_le_div_of_nonneg_right hbd' (sq_nonneg _)
    _ = ‖u‖ := by field_simp [hnu_pos.ne']
    _ < ε / 3 := hu_lt
    _ < ε := by linarith

private lemma tendsto_exp_pole_removable {g : ℂ → ℂ} {w_z yz : ℂ}
    (hg : DifferentiableAt ℂ g w_z) (hgz : g w_z = yz * Complex.exp w_z) :
    Tendsto (fun w : ℂ ↦ g w / (Complex.exp w - Complex.exp w_z) - yz / (w - w_z))
      (𝓝[≠] w_z) (𝓝 (deriv g w_z / Complex.exp w_z - yz / 2)) := by
  have ht_sub : Tendsto (fun w : ℂ ↦ w - w_z) (𝓝[≠] w_z) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have ht0 : Tendsto (fun w : ℂ ↦ w - w_z) (𝓝 w_z) (𝓝 (w_z - w_z)) :=
        (continuousAt_id.sub continuousAt_const).tendsto
      rw [sub_self] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun w hw ↦ sub_ne_zero.mpr (mem_compl_singleton_iff.mp hw)⟩
  have hslope : Tendsto (fun u : ℂ ↦ (Complex.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) := by
    have hd := (Complex.hasDerivAt_exp 0).tendsto_slope_zero
    simpa [slope, Complex.exp_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using hd
  have hinv_exp : Tendsto (fun u : ℂ ↦ u / (Complex.exp u - 1)) (𝓝[≠] 0) (𝓝 1) := by
    have heq : ∀ᶠ u in 𝓝[≠] (0 : ℂ), ((Complex.exp u - 1) / u)⁻¹ = u / (Complex.exp u - 1) :=
      eventually_nhdsWithin_of_forall fun _ _ ↦ inv_div _ _
    refine Tendsto.congr' heq ?_
    simpa using hslope.inv₀ one_ne_zero
  have h1 : Tendsto (fun w : ℂ ↦
        (g w - g w_z) / (w - w_z) * ((w - w_z) / (Complex.exp (w - w_z) - 1)) /
          Complex.exp w_z)
      (𝓝[≠] w_z) (𝓝 (deriv g w_z * 1 / Complex.exp w_z)) :=
    ((hg.hasDerivAt.tendsto_slope_zero.comp ht_sub |>.congr'
      (eventually_nhdsWithin_of_forall fun _ _ ↦ by
        simp [smul_eq_mul, div_eq_mul_inv, mul_comm])).mul
      (hinv_exp.comp ht_sub)).div_const _
  have h2 : Tendsto (fun w : ℂ ↦ yz *
        (((1 - Complex.exp (w - w_z) + (w - w_z)) / (w - w_z) ^ 2) *
          ((w - w_z) / (Complex.exp (w - w_z) - 1))))
      (𝓝[≠] w_z) (𝓝 (yz * ((-1 / 2) * 1))) :=
    tendsto_const_nhds.mul ((tendsto_sub_one_sub_exp_div_sq_ch.comp ht_sub).mul
      (hinv_exp.comp ht_sub))
  have heq : ∀ᶠ w in 𝓝[≠] w_z,
      (g w - g w_z) / (w - w_z) * ((w - w_z) / (Complex.exp (w - w_z) - 1)) / Complex.exp w_z +
        yz * (((1 - Complex.exp (w - w_z) + (w - w_z)) / (w - w_z) ^ 2) *
          ((w - w_z) / (Complex.exp (w - w_z) - 1))) =
      g w / (Complex.exp w - Complex.exp w_z) - yz / (w - w_z) := by
    filter_upwards [eventually_nhdsWithin_of_forall fun w hw ↦
      sub_ne_zero.mpr (mem_compl_singleton_iff.mp hw),
      ht_sub.eventually_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos))] with w hw0 hw1
    have hexp_ne : Complex.exp (w - w_z) - 1 ≠ 0 := fun h0 ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h0)
      have hnorm : ‖w - w_z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw1
      have hk0 : k = 0 := by
        by_contra hkn
        have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
        have h2pi : 2 * Real.pi ≤ ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
          nlinarith [Real.two_le_pi]
        rw [← hk] at h2pi; linarith [Real.two_le_pi]
      rw [hk0, Int.cast_zero, zero_mul] at hk; exact hw0 hk
    have hsplit : Complex.exp w - Complex.exp w_z =
        Complex.exp w_z * (Complex.exp (w - w_z) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    have hzw0 : Complex.exp w_z ≠ 0 := Complex.exp_ne_zero _
    rw [hsplit, hgz]
    field_simp [hw0, hexp_ne, hzw0]; ring
  convert (h1.add h2).congr' heq using 2; ring

private lemma tendsto_circleIntegral_of_slitPlane {y : ℂ → ℂ} {q D r C_y : ℝ}
    (hr0 : 0 < r) (hr : r < q / D) (hCy : 0 ≤ C_y)
    (hy_diff : DifferentiableOn ℂ y (Complex.slitPlane ∩ Metric.ball 0 (q / D)))
    (hy_le : ∀ {w : ℂ}, w ∈ Complex.slitPlane → ‖w‖ ≤ r → ‖y w‖ ≤ C_y)
    {z : ℂ} (hz_ne : r ≠ ‖z‖) {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀_lt : ε₀ < Real.pi / 2) :
    Tendsto (fun ε : ℝ ↦
      Complex.I * ∫ θ in (-(Real.pi - ε))..(Real.pi - ε),
        y (Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)) *
          Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) /
          (Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) - z))
      (𝓝[>] 0) (𝓝 (∮ t in C(0, r), y t / (t - z))) := by
  let F_c : ℝ → ℂ := fun θ ↦
    Complex.I * (y (circleMap 0 r θ) * circleMap 0 r θ / (circleMap 0 r θ - z))
  have hcm_per : ∀ θ : ℝ, circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := fun θ ↦ by
    simp [circleMap, add_mul, Complex.exp_add]
  have hF_per : Function.Periodic F_c (2 * Real.pi) := fun θ ↦ by
    simp [F_c, hcm_per]
  have hcirc_eq : (∮ t in C(0, r), y t / (t - z)) = ∫ θ in (-Real.pi)..Real.pi, F_c θ := by
    rw [circleIntegral]
    have hper_eq := hF_per.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper_eq
    rw [← hper_eq]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_circleMap, smul_eq_mul]
    dsimp [F_c]; ring
  have hmeas_Fc : AEStronglyMeasurable F_c (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    have hcont : ContinuousOn F_c (Set.Ioo (-Real.pi) Real.pi) := fun θ hθ ↦ by
      have hθ_lt : |θ| < Real.pi := abs_lt.mpr ⟨hθ.1, hθ.2⟩
      have hc_eq : circleMap 0 r θ = Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) := by
        rw [circleMap, zero_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0]
      have hc_slit : circleMap 0 r θ ∈ Complex.slitPlane := by
        rw [hc_eq]; exact Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_ch
          (by simpa [Complex.add_im, Complex.mul_im] using hθ_lt))
      have hc_ball : ‖circleMap 0 r θ‖ < q / D := by
        simpa [norm_circleMap_zero, abs_of_pos hr0] using hr
      have hc_ne : circleMap 0 r θ - z ≠ 0 := fun h0 ↦ by
        have := congrArg norm (sub_eq_zero.mp h0)
        rw [norm_circleMap_zero, abs_of_pos hr0] at this; exact hz_ne this
      have hy_at : DifferentiableAt ℂ y (circleMap 0 r θ) :=
        hy_diff.differentiableAt ((Complex.isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds
          ⟨hc_slit, by simpa [Metric.mem_ball, dist_zero_right] using hc_ball⟩)
      have hcm : DifferentiableAt ℂ (fun t : ℂ ↦ (r : ℂ) * Complex.exp (t * Complex.I)) (θ : ℂ) :=
        (differentiableAt_fun_id.mul_const Complex.I).cexp.const_mul (r : ℂ)
      have hcm_eq : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = circleMap 0 r θ := by
        simp [circleMap]
      have hy_at' : DifferentiableAt ℂ y ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        rwa [hcm_eq]
      have hc_ne' : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z ≠ 0 := by rwa [hcm_eq]
      have hd : DifferentiableAt ℂ (fun t : ℂ ↦
          Complex.I * (y ((r : ℂ) * Complex.exp (t * Complex.I)) *
            ((r : ℂ) * Complex.exp (t * Complex.I)) /
            ((r : ℂ) * Complex.exp (t * Complex.I) - z))) (θ : ℂ) :=
        (((hy_at'.comp (θ : ℂ) hcm).mul hcm).div (hcm.sub_const z) hc_ne').const_mul Complex.I
      exact
        (hd.continuousAt.comp_continuousWithinAt Complex.continuous_ofReal.continuousWithinAt).congr
        (fun t _ ↦ by simp [F_c, circleMap]) (by simp [F_c, circleMap])
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hden_pos : 0 < |r - ‖z‖| := abs_sub_pos.mpr hz_ne
  have hFc_bd : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, ‖F_c θ‖ ≤ C_y * r / |r - ‖z‖| := fun θ hθ ↦ by
    have hθ_lt : |θ| < Real.pi := abs_lt.mpr ⟨hθ.1, hθ.2⟩
    have hc_eq : circleMap 0 r θ = Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) := by
      rw [circleMap, zero_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0]
    have hc_slit : circleMap 0 r θ ∈ Complex.slitPlane := by
      rw [hc_eq]; exact Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_ch
        (by simpa [Complex.add_im, Complex.mul_im] using hθ_lt))
    have hc_norm : ‖circleMap 0 r θ‖ = r := by simp [norm_circleMap_zero, abs_of_pos hr0]
    have hden : |r - ‖z‖| ≤ ‖circleMap 0 r θ - z‖ := by
      have htri := abs_norm_sub_norm_le (circleMap 0 r θ) z
      rwa [hc_norm] at htri
    dsimp [F_c]
    rw [norm_mul, Complex.norm_I, one_mul, norm_div, norm_mul, hc_norm]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hy_le hc_slit hc_norm.le) hr0.le)
      hden_pos hden
  have h_dom : Tendsto (fun ε : ℝ ↦
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        (Set.Ioc (-(Real.pi - ε)) (Real.pi - ε)).indicator F_c θ)
      (𝓝[>] 0) (𝓝 (∫ θ in Set.Ioo (-Real.pi) Real.pi, F_c θ)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ C_y * r / |r - ‖z‖|) ?_ ?_ ?_ ?_
    · filter_upwards with ε; exact hmeas_Fc.indicator measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT hε₀0] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      by_cases hm : θ ∈ Set.Ioc (-(Real.pi - ε)) (Real.pi - ε)
      · rw [Set.indicator_of_mem hm]; exact hFc_bd θ hθ
      · rw [Set.indicator_of_notMem hm, norm_zero]; positivity
    · exact integrableOn_const (C := C_y * r / |r - ‖z‖|) (by simp [Real.volume_Ioo])
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hmem_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ ∈ Set.Ioc (-(Real.pi - ε)) (Real.pi - ε) := by
        have h1 : 0 < min (θ - (-Real.pi)) (Real.pi - θ) :=
          lt_min (by linarith [hθ.1]) (by linarith [hθ.2])
        filter_upwards [Ioo_mem_nhdsGT h1] with ε hε
        refine ⟨by linarith [min_le_left (θ - (-Real.pi)) (Real.pi - θ), hε.2],
          by linarith [min_le_right (θ - (-Real.pi)) (Real.pi - θ), hε.2]⟩
      exact tendsto_const_nhds.congr' (hmem_ev.mono fun ε hm ↦ (Set.indicator_of_mem hm F_c).symm)
  rw [hcirc_eq, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine h_dom.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀0] with ε hε
  have hle : -(Real.pi - ε) ≤ Real.pi - ε := by linarith [hε.2, hε₀_lt]
  have hsub : Set.Ioc (-(Real.pi - ε)) (Real.pi - ε) ⊆ Set.Ioo (-Real.pi) Real.pi :=
    fun θ hθ ↦ ⟨by linarith [hθ.1, hε.1], by linarith [hθ.2, hε.1]⟩
  have hce_eq : ∀ θ : ℝ,
      Complex.I * (y (Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)) *
        Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) /
        (Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) - z)) = F_c θ := fun θ ↦ by
    have hc_eq : circleMap 0 r θ = Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) := by
      rw [circleMap, zero_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0]
    simp only [F_c, hc_eq]
  rw [← intervalIntegral.integral_const_mul]
  symm
  calc ∫ θ in (-(Real.pi - ε))..(Real.pi - ε),
        Complex.I * (y (Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)) *
          Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) /
          (Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) - z))
      = ∫ θ in (-(Real.pi - ε))..(Real.pi - ε), F_c θ :=
        intervalIntegral.integral_congr fun θ _ ↦ hce_eq θ
    _ = ∫ θ in Set.Ioc (-(Real.pi - ε)) (Real.pi - ε), F_c θ :=
        intervalIntegral.integral_of_le hle
    _ = ∫ θ in Set.Ioo (-Real.pi) Real.pi ∩ Set.Ioc (-(Real.pi - ε)) (Real.pi - ε), F_c θ := by
        rw [Set.inter_eq_right.mpr hsub]
    _ = ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          (Set.Ioc (-(Real.pi - ε)) (Real.pi - ε)).indicator F_c θ :=
        (MeasureTheory.setIntegral_indicator measurableSet_Ioc).symm

private lemma differentiableOn_uSol_of_sum_bound_ch {q M D : ℝ} (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    DifferentiableOn ℂ (uSol (q : ℂ) a b) (Metric.ball 0 D⁻¹) := by
  have hM : 0 ≤ M := by
    have h0 := hsum 0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_self, dCoeff_zero,
      alphaCoeff_zero, mul_one, norm_one, pow_zero] at h0
    linarith
  have hd_bd : ∀ m : ℕ, ‖dCoeff (q : ℂ) a b m‖ ≤ M * D ^ m :=
    fun m ↦ norm_dCoeff_le_of_sum_bound hD.le hsum m
  have ha := analyticOnNhd_of_norm_le_geom hM hD hd_bd
  have heq : uSol (q : ℂ) a b = fun z : ℂ ↦ ∑' n : ℕ, dCoeff (q : ℂ) a b n * z ^ n :=
    funext (uSol_def (q : ℂ) a b)
  rw [heq]
  exact ha.differentiableOn

private lemma ySol_eq_cauchyHeine_of_components {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hzR : ‖z‖ < R) (hR : R < q / D)
    (y : ℂ → ℂ) (yRot : ℝ → ℂ → ℂ) (κ : ℂ → ℂ)
    (hy_diff : DifferentiableOn ℂ y (Complex.slitPlane ∩ Metric.ball 0 (q / D)))
    (hy_bd : ∃ C_y ≥ 0, ∀ {w : ℂ}, w ∈ Complex.slitPlane → ‖w‖ ≤ R → ‖y w‖ ≤ C_y)
    (hyRot_diff : DifferentiableOn ℂ (yRot (Real.pi / 2))
      {w : ℂ | Real.pi / 2 - Real.pi < w.im ∧ w.im < Real.pi + Real.pi / 2 ∧
        ‖Complex.exp w‖ < q / D})
    (hyRot_eq : ∀ {w : ℂ}, 0 < w.im → w.im < Real.pi → ‖Complex.exp w‖ < q / D →
      yRot (Real.pi / 2) w = y (Complex.exp w))
    (hy_sub : ∀ {w₀ : ℂ}, -Real.pi < w₀.im → w₀.im < 0 → Real.pi + w₀.im < Real.pi / 2 →
      ‖Complex.exp w₀‖ < q / D →
      y (Complex.exp w₀) - yRot (Real.pi / 2) (w₀ + 2 * Real.pi * Complex.I) =
        2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b *
          κ (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2) *
          uSol (q : ℂ) a b (Complex.exp w₀))
    (hκ_cont : ContinuousOn κ Complex.slitPlane)
    (hκ_bd0 : ∃ C_κ ≥ 0, ∀ x : ℝ, 0 < x → ‖κ (x : ℂ)‖ ≤ C_κ) :
    y z = stokesMult (q : ℂ) a b *
        (∫ t in Set.Ioo (0 : ℝ) R,
          κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))) +
      (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), y t / (t - z)) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hR_pos : 0 < R := hz_pos.trans hzR
  have harg_lt : |z.arg| < Real.pi := abs_arg_lt_pi_of_slitPlane_ch hz
  obtain ⟨C_y, hCy, hy_le⟩ := hy_bd
  obtain ⟨C_κ, hCκ, hκ_le⟩ := hκ_bd0
  have hu_diff : DifferentiableOn ℂ (uSol (q : ℂ) a b) (Metric.ball 0 (1 / D)) := by
    simpa [one_div] using differentiableOn_uSol_of_sum_bound_ch hD hsum
  have hR_invD : R < 1 / D := hR.trans (by
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
    exact mul_lt_of_lt_one_left (inv_pos.mpr hD) hq1)
  have hu_bd : ∃ C_u ≥ 0, ∀ t : ℝ, 0 ≤ t → t ≤ R → ‖uSol (q : ℂ) a b (-(t : ℂ))‖ ≤ C_u := by
    have hDR : D * R < 1 := by
      calc D * R < D * (q / D) := mul_lt_mul_of_pos_left hR hD
        _ = q := mul_div_cancel₀ q hD.ne'
        _ < 1 := hq1
    refine ⟨M / (1 - D * R), by positivity, fun t ht0 htR ↦ ?_⟩
    have hsu : Summable fun m : ℕ ↦ ‖dCoeff (q : ℂ) a b m * (-(t : ℂ)) ^ m‖ := by
      refine ((summable_geometric_of_lt_one (by positivity) hDR).mul_left M).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0, mul_pow,
        ← mul_assoc]
      exact mul_le_mul (norm_dCoeff_le_of_sum_bound hD.le hsum m) (pow_le_pow_left₀ ht0 htR m)
        (pow_nonneg ht0 m) (by positivity)
    have hgeom : Summable fun m : ℕ ↦ M * (D * R) ^ m :=
      (summable_geometric_of_lt_one (by positivity) hDR).mul_left M
    rw [uSol_def]
    refine (norm_tsum_le_tsum_norm hsu).trans ((hsu.tsum_le_tsum (fun m ↦ ?_) hgeom).trans_eq ?_)
    · rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0, mul_pow,
        ← mul_assoc]
      exact mul_le_mul (norm_dCoeff_le_of_sum_bound hD.le hsum m) (pow_le_pow_left₀ ht0 htR m)
        (pow_nonneg ht0 m) (by positivity)
    · rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hDR]; ring
  obtain ⟨C_u, hCu, hu_le⟩ := hu_bd
  let w_z : ℂ := Complex.log z
  have hw_z_exp : Complex.exp w_z = z := Complex.exp_log hz0
  have hw_z_re : w_z.re = Real.log ‖z‖ := Complex.log_re z
  have hw_z_im : w_z.im = z.arg := Complex.log_im z
  let x_R : ℝ := Real.log R
  have hw_z_lt_R : w_z.re < x_R := by rw [hw_z_re]; exact Real.log_lt_log hz_pos hzR
  let δ_z : ℝ := (Real.pi - |z.arg|) / 2
  have hδz0 : 0 < δ_z := half_pos (sub_pos.mpr harg_lt)
  let ε₀ : ℝ := min (Real.pi / 4) (δ_z / 2)
  have hε₀0 : 0 < ε₀ := lt_min (by positivity) (half_pos hδz0)
  have hε₀_lt_pi : ε₀ < Real.pi / 2 := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  have hε₀_le_δ : ε₀ ≤ δ_z := (min_le_right _ _).trans (by linarith)
  have hrect_step : ∀ ρ : ℝ, 0 < ρ → ρ < ‖z‖ → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ((∫ x in (Real.log ρ)..x_R,
          y (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I)) *
            Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) /
            (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) - z)) -
        (∫ x in (Real.log ρ)..x_R,
          y (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I)) *
            Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I) /
            (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I) - z))) +
        (Complex.I * (∫ θ in (-(Real.pi - ε))..(Real.pi - ε),
          y (Complex.exp ((x_R : ℂ) + (θ : ℂ) * Complex.I)) *
            Complex.exp ((x_R : ℂ) + (θ : ℂ) * Complex.I) /
            (Complex.exp ((x_R : ℂ) + (θ : ℂ) * Complex.I) - z)) -
        Complex.I * (∫ θ in (-(Real.pi - ε))..(Real.pi - ε),
          y (Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I)) *
            Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) /
            (Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) - z))) =
      2 * Real.pi * Complex.I * y z := by
    intro ρ hρ0 hρz ε hε0 hε_le
    let a_x : ℝ := Real.log ρ
    let c_y : ℝ := -(Real.pi - ε)
    let d_y : ℝ := Real.pi - ε
    have ha_lt : a_x < w_z.re := by rw [hw_z_re]; exact Real.log_lt_log hρ0 hρz
    have hc_lt : c_y < w_z.im := by
      have : ε < δ_z := hε_le.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδz0))
      rw [hw_z_im]; dsimp [c_y, δ_z] at *; linarith [abs_lt.mp harg_lt, neg_abs_le z.arg]
    have hd_lt : w_z.im < d_y := by
      have : ε < δ_z := hε_le.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδz0))
      rw [hw_z_im]; dsimp [d_y, δ_z] at *; linarith [le_abs_self z.arg]
    have ha_le_R : a_x ≤ x_R := (ha_lt.trans hw_z_lt_R).le
    have hc_le_d : c_y ≤ d_y := by dsimp [c_y, d_y]; linarith [hε₀_lt_pi]
    let g : ℂ → ℂ := fun w ↦ y (Complex.exp w) * Complex.exp w
    have hg_diff_pt : ∀ w ∈ Set.Icc a_x x_R ×ℂ Set.Icc c_y d_y, DifferentiableAt ℂ g w := by
      intro w hw
      have him_lt : |w.im| < Real.pi := abs_lt.mpr
        ⟨by have := hw.2.1; dsimp [c_y] at this; linarith,
         by have := hw.2.2; dsimp [d_y] at this; linarith⟩
      have hexp_slit : Complex.exp w ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_ch him_lt)
      have hexp_rad : ‖Complex.exp w‖ < q / D := by
        rw [Complex.norm_exp]
        calc Real.exp w.re ≤ Real.exp x_R := Real.exp_le_exp.mpr hw.1.2
          _ = R := Real.exp_log hR_pos
          _ < q / D := hR
      have hy_at : DifferentiableAt ℂ y (Complex.exp w) :=
        hy_diff.differentiableAt ((Complex.isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds
          ⟨hexp_slit, by simpa [Metric.mem_ball, dist_zero_right] using hexp_rad⟩)
      exact (hy_at.comp w Complex.differentiableAt_exp).mul Complex.differentiableAt_exp
    have hwz_mem : w_z ∈ Set.Icc a_x x_R ×ℂ Set.Icc c_y d_y :=
      ⟨⟨ha_lt.le, hw_z_lt_R.le⟩, ⟨hc_lt.le, hd_lt.le⟩⟩
    have hgz : g w_z = y z * Complex.exp w_z := by dsimp [g]; rw [hw_z_exp]
    let L : ℂ := deriv g w_z / Complex.exp w_z - y z / 2
    let H : ℂ → ℂ := fun w ↦ if w = w_z then L else g w / (Complex.exp w - z) - y z / (w - w_z)
    have hden_ne : ∀ w ∈ Set.Icc a_x x_R ×ℂ Set.Icc c_y d_y, w ≠ w_z →
        Complex.exp w - z ≠ 0 := fun w hw hne h0 ↦ by
      rw [sub_eq_zero, ← hw_z_exp, Complex.exp_eq_exp_iff_exists_int] at h0
      obtain ⟨k, hk⟩ := h0
      have him_bd : -(2 * Real.pi) < w.im - w_z.im ∧ w.im - w_z.im < 2 * Real.pi := by
        have hw1 : -Real.pi < w.im := by have := hw.2.1; dsimp [c_y] at this; linarith
        have hw2 : w.im < Real.pi := by have := hw.2.2; dsimp [d_y] at this; linarith
        have hz1 : -Real.pi < w_z.im := by rw [hw_z_im]; exact (abs_lt.mp harg_lt).1
        have hz2 : w_z.im < Real.pi := by rw [hw_z_im]; exact (abs_lt.mp harg_lt).2
        constructor <;> linarith
      have him : w.im - w_z.im = (k : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hk
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im, Complex.I_re,
          mul_zero, add_zero, mul_one, Complex.ofReal_re, Complex.intCast_im,
          zero_mul, Complex.intCast_re, Complex.mul_re, Complex.re_ofNat, sub_zero] at this
        linarith
      have hk0 : k = 0 := by
        have h1 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
        have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
        have h2' : k < (1 : ℤ) := by exact_mod_cast h2
        omega
      rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
      exact hne hk
    have hH_diff : ∀ w ∈ Set.Icc a_x x_R ×ℂ Set.Icc c_y d_y, w ≠ w_z →
        DifferentiableAt ℂ H w := fun w hw hne ↦ by
      have hd1 : DifferentiableAt ℂ (fun u ↦ g u / (Complex.exp u - z) - y z / (u - w_z)) w :=
        ((hg_diff_pt w hw).div (Complex.differentiableAt_exp.sub_const z) (hden_ne w hw hne)).sub
          ((differentiableAt_const _).div (differentiableAt_fun_id.sub_const w_z)
            (sub_ne_zero.mpr hne))
      refine hd1.congr_of_eventuallyEq (Eventually.mono (isOpen_compl_singleton.mem_nhds hne)
        fun u hu ↦ by simp [H, mem_compl_singleton_iff.mp hu])
    have hH_cont : ContinuousOn H (Set.uIcc a_x x_R ×ℂ Set.uIcc c_y d_y) := by
      rw [Set.uIcc_of_le ha_le_R, Set.uIcc_of_le hc_le_d]
      intro w hw
      by_cases hne : w = w_z
      · subst hne
        have ht : Tendsto H (𝓝[≠] w_z) (𝓝 (H w_z)) := by
          have ht0 := tendsto_exp_pole_removable (hg_diff_pt w_z hwz_mem) hgz
          rw [show H w_z = L by simp [H]]
          refine ht0.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
          simp [H, mem_compl_singleton_iff.mp hu, hw_z_exp]
        have hca : ContinuousAt H w_z := by
          rw [Metric.continuousAt_iff]; intro η hη
          obtain ⟨δ', hδ'0, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht η hη
          refine ⟨δ', hδ'0, fun {u} hu ↦ ?_⟩
          rcases eq_or_ne u w_z with rfl | hne'
          · simpa using hη
          · exact hδ' hne' hu
        exact hca.continuousWithinAt
      · exact (hH_diff w hw hne).continuousAt.continuousWithinAt
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable H
      ⟨a_x, c_y⟩ ⟨x_R, d_y⟩ {w_z} (countable_singleton w_z) hH_cont fun w hw ↦ by
        have h1 : w ∈ Set.Icc a_x x_R ×ℂ Set.Icc c_y d_y := by
          rw [min_eq_left ha_le_R, max_eq_right ha_le_R, min_eq_left hc_le_d,
            max_eq_right hc_le_d] at hw
          exact ⟨Set.Ioo_subset_Icc_self hw.1.1, Set.Ioo_subset_Icc_self hw.1.2⟩
        exact hH_diff w h1 fun h0 ↦ hw.2 (Set.mem_singleton_iff.mpr h0)
    have hinv := Complex.integral_boundary_rect_inv_sub ha_lt hw_z_lt_R hc_lt hd_lt
    have hside_split : ∀ (γ : ℝ → ℂ) (u v : ℝ), ContinuousOn γ (Set.uIcc u v) →
        (∀ t ∈ Set.uIcc u v, γ t ≠ w_z) →
        (∀ t ∈ Set.uIcc u v, γ t ∈ Set.Icc a_x x_R ×ℂ Set.Icc c_y d_y) →
        (∫ t in u..v, H (γ t)) =
          (∫ t in u..v, g (γ t) / (Complex.exp (γ t) - z)) -
            y z * ∫ t in u..v, (γ t - w_z)⁻¹ := by
      intro γ u v hγ hne hmem
      have hcg : ContinuousOn (fun t ↦ g (γ t) / (Complex.exp (γ t) - z)) (Set.uIcc u v) :=
        fun t ht ↦
          (((hg_diff_pt (γ t) (hmem t ht)).div (Complex.differentiableAt_exp.sub_const z)
            (hden_ne (γ t) (hmem t ht) (hne t ht))).continuousAt).comp_continuousWithinAt
            (hγ t ht)
      have hcp : ContinuousOn (fun t ↦ y z / (γ t - w_z)) (Set.uIcc u v) :=
        continuousOn_const.div (hγ.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr (hne t ht)
      have hcongr : ∫ t in u..v, H (γ t) =
          ∫ t in u..v, g (γ t) / (Complex.exp (γ t) - z) - y z / (γ t - w_z) :=
        intervalIntegral.integral_congr fun t ht ↦ by simp [H, hne t ht]
      rw [hcongr, intervalIntegral.integral_sub hcg.intervalIntegrable hcp.intervalIntegrable]
      congr 1; simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    have hux : Set.uIcc a_x x_R = Set.Icc a_x x_R := Set.uIcc_of_le ha_le_R
    have huy : Set.uIcc c_y d_y = Set.Icc c_y d_y := Set.uIcc_of_le hc_le_d
    have hs1 := hside_split (fun x : ℝ ↦ (x : ℂ) + (c_y : ℂ) * Complex.I) a_x x_R
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x _ h0 ↦ hc_lt.ne (by simpa using congrArg Complex.im h0))
      (fun x hx ↦ ⟨by simpa [← hux] using hx, by simp [hc_le_d]⟩)
    have hs2 := hside_split (fun x : ℝ ↦ (x : ℂ) + (d_y : ℂ) * Complex.I) a_x x_R
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x _ h0 ↦ hd_lt.ne' (by simpa using congrArg Complex.im h0))
      (fun x hx ↦ ⟨by simpa [← hux] using hx, by simp [hc_le_d]⟩)
    have hs3 := hside_split (fun y : ℝ ↦ (x_R : ℂ) + (y : ℂ) * Complex.I) c_y d_y
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y _ h0 ↦ hw_z_lt_R.ne' (by simpa using congrArg Complex.re h0))
      (fun y hy ↦ ⟨by simp [ha_le_R], by simpa [← huy] using hy⟩)
    have hs4 := hside_split (fun y : ℝ ↦ (a_x : ℂ) + (y : ℂ) * Complex.I) c_y d_y
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y _ h0 ↦ ha_lt.ne (by simpa using congrArg Complex.re h0))
      (fun y hy ↦ ⟨by simp [ha_le_R], by simpa [← huy] using hy⟩)
    simp only at hc
    rw [hs1, hs2, hs3, hs4] at hc
    have hdiff_zero :
        (((∫ x in a_x..x_R, g ((x : ℂ) + (c_y : ℂ) * Complex.I) /
            (Complex.exp ((x : ℂ) + (c_y : ℂ) * Complex.I) - z)) -
          (∫ x in a_x..x_R, g ((x : ℂ) + (d_y : ℂ) * Complex.I) /
            (Complex.exp ((x : ℂ) + (d_y : ℂ) * Complex.I) - z))) +
          (Complex.I • (∫ y in c_y..d_y, g ((x_R : ℂ) + (y : ℂ) * Complex.I) /
            (Complex.exp ((x_R : ℂ) + (y : ℂ) * Complex.I) - z)) -
          Complex.I • (∫ y in c_y..d_y, g ((a_x : ℂ) + (y : ℂ) * Complex.I) /
            (Complex.exp ((a_x : ℂ) + (y : ℂ) * Complex.I) - z)))) -
        y z * (((∫ x in a_x..x_R, ((x : ℂ) + (c_y : ℂ) * Complex.I - w_z)⁻¹) -
          (∫ x in a_x..x_R, ((x : ℂ) + (d_y : ℂ) * Complex.I - w_z)⁻¹)) +
          Complex.I * (∫ y in c_y..d_y, ((x_R : ℂ) + (y : ℂ) * Complex.I - w_z)⁻¹) -
          Complex.I * (∫ y in c_y..d_y, ((a_x : ℂ) + (y : ℂ) * Complex.I - w_z)⁻¹)) = 0 := by
      have := hc
      simp only [smul_eq_mul] at this ⊢
      linear_combination this
    rw [hinv, sub_eq_zero] at hdiff_zero
    simpa only [g, a_x, c_y, d_y, smul_eq_mul] using
      hdiff_zero.trans (by ring)
  have hc_ray_pos : 0 < ‖z‖ * Real.sin ((Real.pi - |z.arg|) / 4) :=
    mul_pos hz_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [abs_nonneg z.arg]))
  have hcut_lim : ∀ ρ : ℝ, 0 < ρ → ρ < ‖z‖ →
      Tendsto (fun ε : ℝ ↦
        (∫ x in (Real.log ρ)..x_R,
          y (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I)) *
            Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) /
            (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) - z)) -
        (∫ x in (Real.log ρ)..x_R,
          y (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I)) *
            Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I) /
            (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I) - z)))
      (𝓝[>] 0)
      (𝓝 (2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b *
        ∫ t in ρ..R, κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ)))) := by
    intro ρ hρ0 hρz
    let a_x : ℝ := Real.log ρ
    have ha_le_R : a_x ≤ x_R := Real.log_le_log hρ0 (hρz.le.trans hzR.le)
    let J : ℝ → ℝ → ℂ := fun ε x ↦
      y (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I)) *
          Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) /
          (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) - z) -
        y (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I)) *
          Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I) /
          (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I) - z)
    let J₀ : ℝ → ℂ := fun x ↦
      2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b *
        κ ((q : ℂ) ^ 2 * (Real.exp x : ℂ)) * uSol (q : ℂ) a b (-(Real.exp x : ℂ)) *
        ((Real.exp x : ℂ) / (z + (Real.exp x : ℂ)))
    have hside_int : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ s : ℝ, |s| = 1 →
        ContinuousOn (fun x : ℝ ↦
          y (Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I) /
            (Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I) - z))
          (Set.Icc a_x x_R) := fun ε hε0 hε_le s hs x hx ↦ by
      have him_lt : |((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I).im| < Real.pi := by
        simpa [Complex.add_im, Complex.mul_im, abs_mul, hs,
          abs_of_pos (by linarith : 0 < Real.pi - ε)]
          using (by linarith : Real.pi - ε < Real.pi)
      have hexp_slit : Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I) ∈
          Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_ch him_lt)
      have hexp_rad :
          ‖Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I)‖ < q / D := by
        have hre : ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I).re = x := by
          simp [Complex.add_re, Complex.mul_re]
        rw [Complex.norm_exp, hre]
        calc Real.exp x ≤ Real.exp x_R := Real.exp_le_exp.mpr hx.2
          _ = R := Real.exp_log hR_pos
          _ < q / D := hR
      have hden_ne : Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I) - z ≠ 0 := by
        have hε_lt : ε < δ_z :=
          hε_le.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδz0))
        have hlow := ray_sub_z_lower_bound hz hε0.le hε_lt s hs x
        intro h0; rw [h0, norm_zero] at hlow; linarith
      have hy_at : DifferentiableAt ℂ y
          (Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I)) :=
        hy_diff.differentiableAt ((Complex.isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds
          ⟨hexp_slit, by simpa [Metric.mem_ball, dist_zero_right] using hexp_rad⟩)
      have hcexp : DifferentiableAt ℂ (fun u : ℂ ↦
          Complex.exp (u + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I)) (x : ℂ) :=
        (differentiableAt_fun_id.add_const _).cexp
      exact (((hy_at.comp (x : ℂ) hcexp).mul hcexp).div
        (hcexp.sub_const z) hden_ne).continuousAt.comp_continuousWithinAt
        Complex.continuous_ofReal.continuousWithinAt
    have h_dom : Tendsto (fun ε : ℝ ↦ ∫ x in a_x..x_R, J ε x) (𝓝[>] 0)
        (𝓝 (∫ x in a_x..x_R, J₀ x)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ 2 * C_y * R / (‖z‖ * Real.sin ((Real.pi - |z.arg|) / 4)))
        ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsGT hε₀0] with ε hε
        have hcont : ContinuousOn (J ε) (Set.Icc a_x x_R) := by
          have h1 := hside_int ε hε.1 hε.2.le (-1) (by norm_num)
          have h2 := hside_int ε hε.1 hε.2.le 1 (by norm_num)
          exact (h1.sub h2).congr fun x _ ↦ by simp [J, one_mul]
        rw [Set.uIoc_of_le ha_le_R]
        exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
      · filter_upwards [Ioo_mem_nhdsGT hε₀0] with ε hε
        filter_upwards with x hx
        rw [Set.uIoc_of_le ha_le_R] at hx
        have h_term : ∀ s : ℝ, |s| = 1 →
            ‖y (Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I)) *
                Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I) /
                (Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I) - z)‖ ≤
              C_y * R / (‖z‖ * Real.sin ((Real.pi - |z.arg|) / 4)) := fun s hs ↦ by
          have him_lt : |((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I).im| < Real.pi := by
            simpa [Complex.add_im, Complex.mul_im, abs_mul, hs,
              abs_of_pos (by linarith [hε.2] : 0 < Real.pi - ε)]
              using (by linarith [hε.1] : Real.pi - ε < Real.pi)
          have hexp_slit : Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I) ∈
              Complex.slitPlane :=
            Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_ch him_lt)
          have hexp_le_R :
              ‖Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I)‖ ≤ R := by
            have hre : ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I).re = x := by
              simp [Complex.add_re, Complex.mul_re]
            rw [Complex.norm_exp, hre]
            calc Real.exp x ≤ Real.exp x_R := Real.exp_le_exp.mpr hx.2
              _ = R := Real.exp_log hR_pos
          have hε_lt : ε < δ_z :=
            hε.2.le.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδz0))
          have hlow := ray_sub_z_lower_bound hz hε.1.le hε_lt s hs x
          rw [norm_div, norm_mul]
          exact div_le_div₀ (by positivity)
            (mul_le_mul (hy_le hexp_slit hexp_le_R) hexp_le_R (norm_nonneg _) hCy)
            hc_ray_pos hlow
        have h1 := h_term (-1) (by norm_num)
        have h2 := h_term 1 (by norm_num)
        dsimp [J]; simp only [neg_one_mul, one_mul] at h1 h2
        calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ C_y * R / (‖z‖ * Real.sin ((Real.pi - |z.arg|) / 4)) +
                C_y * R / (‖z‖ * Real.sin ((Real.pi - |z.arg|) / 4)) := add_le_add h1 h2
          _ = 2 * C_y * R / (‖z‖ * Real.sin ((Real.pi - |z.arg|) / 4)) := by ring
      · filter_upwards with x hx
        rw [Set.uIoc_of_le ha_le_R] at hx
        have h_exp_R : Real.exp x ≤ R := (Real.exp_le_exp.mpr hx.2).trans_eq (Real.exp_log hR_pos)
        let w_pi : ℂ := (x : ℂ) + (Real.pi : ℂ) * Complex.I
        have hw_pi_mem : w_pi ∈ {w : ℂ | Real.pi / 2 - Real.pi < w.im ∧
            w.im < Real.pi + Real.pi / 2 ∧ ‖Complex.exp w‖ < q / D} := by
          refine ⟨by simp [w_pi]; linarith [Real.pi_pos],
            by simp [w_pi]; linarith [Real.pi_pos], ?_⟩
          rw [Complex.norm_exp]; simpa [w_pi] using h_exp_R.trans_lt hR
        have hyRot_cont : ContinuousAt (yRot (Real.pi / 2)) w_pi := by
          have hopen : IsOpen {w : ℂ | Real.pi / 2 - Real.pi < w.im ∧
              w.im < Real.pi + Real.pi / 2 ∧ ‖Complex.exp w‖ < q / D} :=
            (isOpen_lt continuous_const Complex.continuous_im).inter
              ((isOpen_lt Complex.continuous_im continuous_const).inter
                (isOpen_lt Complex.continuous_exp.norm continuous_const))
          exact (hyRot_diff.differentiableAt (hopen.mem_nhds hw_pi_mem)).continuousAt
        have hw_hi_tend : Tendsto (fun ε : ℝ ↦ (x : ℂ) + ((Real.pi - ε : ℝ) : ℂ) * Complex.I)
            (𝓝[>] 0) (𝓝 w_pi) := by
          have hc : Continuous (fun ε : ℝ ↦ (x : ℂ) + ((Real.pi - ε : ℝ) : ℂ) * Complex.I) := by
            fun_prop
          simpa [w_pi] using hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
        have hw_lo2_tend : Tendsto (fun ε : ℝ ↦
            ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) + 2 * Real.pi * Complex.I)
            (𝓝[>] 0) (𝓝 w_pi) := by
          have heq : (fun ε : ℝ ↦ ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) +
              2 * Real.pi * Complex.I) =
              fun ε : ℝ ↦ (x : ℂ) + ((Real.pi + ε : ℝ) : ℂ) * Complex.I := by
            ext ε; push_cast; ring
          rw [heq]
          have hc : Continuous (fun ε : ℝ ↦ (x : ℂ) + ((Real.pi + ε : ℝ) : ℂ) * Complex.I) := by
            fun_prop
          simpa [w_pi] using hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
        have hy_hi_tend : Tendsto (fun ε : ℝ ↦
            y (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I)))
            (𝓝[>] 0) (𝓝 (yRot (Real.pi / 2) w_pi)) := by
          refine (hyRot_cont.tendsto.comp hw_hi_tend).congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hε₀0] with ε hε
          refine hyRot_eq ?_ ?_ ?_
          · simp [Complex.add_im, Complex.mul_im]; linarith [hε.2, hε₀_lt_pi]
          · simp [Complex.add_im, Complex.mul_im]; linarith [hε.1]
          · rw [Complex.norm_exp]; simpa [Complex.add_re, Complex.mul_re] using h_exp_R.trans_lt hR
        have hy_lo2_tend : Tendsto (fun ε : ℝ ↦
            yRot (Real.pi / 2) (((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) +
              2 * Real.pi * Complex.I))
            (𝓝[>] 0) (𝓝 (yRot (Real.pi / 2) w_pi)) :=
          hyRot_cont.tendsto.comp hw_lo2_tend
        have h_jump_tend : Tendsto (fun ε : ℝ ↦
            y (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I)) -
              yRot (Real.pi / 2) (((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) +
                2 * Real.pi * Complex.I))
            (𝓝[>] 0)
            (𝓝 (2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b *
              κ ((q : ℂ) ^ 2 * (Real.exp x : ℂ)) * uSol (q : ℂ) a b (-(Real.exp x : ℂ)))) := by
          have hkap_tend : Tendsto (fun ε : ℝ ↦
              κ (Complex.exp (((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) +
                Real.pi * Complex.I) * (q : ℂ) ^ 2))
              (𝓝[>] 0) (𝓝 (κ ((q : ℂ) ^ 2 * (Real.exp x : ℂ)))) := by
            have heq_arg : ∀ ε : ℝ,
                Complex.exp (((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) +
                  Real.pi * Complex.I) * (q : ℂ) ^ 2 =
                ((q : ℂ) ^ 2 * (Real.exp x : ℂ)) * Complex.exp ((ε : ℂ) * Complex.I) := fun ε ↦ by
              rw [show ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) + Real.pi * Complex.I =
                (x : ℂ) + (ε : ℂ) * Complex.I by push_cast; ring,
                Complex.exp_add, Complex.ofReal_exp]
              ring
            simp_rw [heq_arg]
            have hlim_arg : Tendsto (fun ε : ℝ ↦
                ((q : ℂ) ^ 2 * (Real.exp x : ℂ)) * Complex.exp ((ε : ℂ) * Complex.I))
                (𝓝[>] 0) (𝓝 ((q : ℂ) ^ 2 * (Real.exp x : ℂ))) := by
              have hc : Continuous (fun ε : ℝ ↦
                  ((q : ℂ) ^ 2 * (Real.exp x : ℂ)) * Complex.exp ((ε : ℂ) * Complex.I)) := by
                fun_prop
              simpa using hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
            have hmem_slit : (q : ℂ) ^ 2 * (Real.exp x : ℂ) ∈ Complex.slitPlane :=
              Or.inl (by
                rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
                exact mul_pos (sq_pos_of_pos hq0) (Real.exp_pos x))
            exact (hκ_cont.continuousAt (Complex.isOpen_slitPlane.mem_nhds hmem_slit)).tendsto.comp
              hlim_arg
          have hu_tend : Tendsto (fun ε : ℝ ↦
              uSol (q : ℂ) a b (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I)))
              (𝓝[>] 0) (𝓝 (uSol (q : ℂ) a b (-(Real.exp x : ℂ)))) := by
            have harg_tend : Tendsto (fun ε : ℝ ↦
                Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I))
                (𝓝[>] 0) (𝓝 (-(Real.exp x : ℂ))) := by
              have hc : Continuous (fun ε : ℝ ↦
                  Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I)) := by fun_prop
              have h0 := hc.continuousAt (x := (0 : ℝ)).tendsto
              have hval : Complex.exp ((x : ℂ) + (-(Real.pi - 0) : ℝ) * Complex.I) =
                  -(Real.exp x : ℂ) := by
                rw [sub_zero, Complex.ofReal_neg, Complex.exp_add, Complex.ofReal_exp, neg_mul,
                  Complex.exp_neg_pi_mul_I, mul_neg_one]
              rw [hval] at h0
              exact h0.mono_left nhdsWithin_le_nhds
            have hmem_ball : -(Real.exp x : ℂ) ∈ Metric.ball (0 : ℂ) (1 / D) := by
              rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos x).le]
              exact h_exp_R.trans_lt hR_invD
            have hu_at := hu_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hmem_ball)
            exact hu_at.continuousAt.tendsto.comp harg_tend
          have hprod :=
            ((tendsto_const_nhds (x := 2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b)).mul
              hkap_tend).mul hu_tend
          refine hprod.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hε₀0] with ε hε
          have him_eq : ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I).im = -(Real.pi - ε) := by
            simp [Complex.add_im, Complex.mul_im]
          refine (hy_sub ?_ ?_ ?_ ?_).symm
          · rw [him_eq]; linarith [hε.1]
          · rw [him_eq]; linarith [hε.2, hε₀_lt_pi]
          · rw [him_eq]; linarith [lt_trans hε.2 hε₀_lt_pi]
          · rw [Complex.norm_exp]; simpa [Complex.add_re, Complex.mul_re] using h_exp_R.trans_lt hR
        have hy_diff_tend : Tendsto (fun ε : ℝ ↦
            y (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I)) -
              y (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I)))
            (𝓝[>] 0)
            (𝓝 (2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b *
              κ ((q : ℂ) ^ 2 * (Real.exp x : ℂ)) * uSol (q : ℂ) a b (-(Real.exp x : ℂ)))) := by
          have heq_sub : (fun ε : ℝ ↦
              y (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I)) -
                y (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I))) =
              fun ε : ℝ ↦
                (y (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I)) -
                  yRot (Real.pi / 2) (((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) +
                    2 * Real.pi * Complex.I)) +
                (yRot (Real.pi / 2) (((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) +
                    2 * Real.pi * Complex.I) -
                  y (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I))) := by
            ext ε; ring
          rw [heq_sub]
          simpa using h_jump_tend.add (hy_lo2_tend.sub hy_hi_tend)
        have hf_tend : ∀ s : ℝ, |s| = 1 →
            Tendsto (fun ε : ℝ ↦
              Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I) /
                (Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I) - z))
              (𝓝[>] 0) (𝓝 ((Real.exp x : ℂ) / (z + (Real.exp x : ℂ)))) := fun s hs ↦ by
          have hden_lim : -(Real.exp x : ℂ) - z ≠ 0 := by
            intro h0
            have h0' : (-(Real.exp x : ℂ) : ℂ) = z := sub_eq_zero.mp h0
            rw [← h0'] at hz
            rcases hz with hre | him
            · rw [Complex.neg_re, Complex.ofReal_re] at hre; linarith [Real.exp_pos x]
            · simp at him
          have hval_eq : -(Real.exp x : ℂ) / (-(Real.exp x : ℂ) - z) =
              (Real.exp x : ℂ) / (z + (Real.exp x : ℂ)) := by
            have hzx : z + (Real.exp x : ℂ) ≠ 0 := fun h0 ↦ hden_lim (by linear_combination -h0)
            field_simp [hden_lim, hzx]; ring
          have hc : Continuous (fun ε : ℝ ↦
              Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I)) := by fun_prop
          have hlim0 : Complex.exp ((x : ℂ) + ((s * (Real.pi - 0) : ℝ) : ℂ) * Complex.I) =
              -(Real.exp x : ℂ) := by
            have hpi : Complex.exp (((s * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
              rcases abs_eq zero_le_one |>.mp hs with rfl | rfl
              · simp
              · simp [neg_mul]
            rw [sub_zero, Complex.exp_add, Complex.ofReal_exp, hpi, mul_neg_one]
          have hden0 :
              Complex.exp ((x : ℂ) + ((s * (Real.pi - 0) : ℝ) : ℂ) * Complex.I) - z ≠ 0 := by
            rw [hlim0]; exact hden_lim
          have hca : ContinuousAt (fun ε : ℝ ↦
              Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I) /
                (Complex.exp ((x : ℂ) + ((s * (Real.pi - ε) : ℝ) : ℂ) * Complex.I) - z)) 0 :=
            hc.continuousAt.div (hc.continuousAt.sub continuousAt_const) hden0
          have h0 := hca.tendsto
          rw [hlim0, hval_eq] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        have hf_lo := hf_tend (-1) (by norm_num)
        have hf_hi := hf_tend 1 (by norm_num)
        simp only [neg_one_mul, one_mul] at hf_lo hf_hi
        have heq_J : (fun ε : ℝ ↦ J ε x) = fun ε : ℝ ↦
            (y (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I)) -
                y (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I))) *
              (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) /
                (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) - z)) +
            y (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I)) *
              (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) /
                  (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) - z) -
                Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I) /
                  (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I) - z)) := by
          ext ε; dsimp [J]; ring
        rw [heq_J]
        have h_extra : Tendsto (fun ε : ℝ ↦
            y (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I)) *
              (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) /
                  (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) - z) -
                Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I) /
                  (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I) - z)))
            (𝓝[>] 0) (𝓝 0) := by
          simpa using hy_hi_tend.mul (hf_lo.sub hf_hi)
        simpa [J₀, mul_assoc] using (hy_diff_tend.mul hf_lo).add h_extra
    have h_sub_int : (∫ x in a_x..x_R, J₀ x) =
        2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b *
          ∫ t in ρ..R, κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ)) := by
      let F_t : ℝ → ℂ := fun t ↦
        κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))
      have hJ₀_eq : (fun x : ℝ ↦ J₀ x) = fun x : ℝ ↦
          (2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b) * (F_t (Real.exp x) * Real.exp x) := by
        ext x; dsimp [J₀, F_t]; ring
      have hFt_cont : ContinuousOn F_t (Set.Icc ρ R) := fun t ht ↦ by
        have ht_pos : 0 < t := hρ0.trans_le ht.1
        have hqt_slit : (q : ℂ) ^ 2 * (t : ℂ) ∈ Complex.slitPlane :=
          Or.inl (by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
            exact mul_pos (sq_pos_of_pos hq0) ht_pos)
        have hnt_ball : -(t : ℂ) ∈ Metric.ball (0 : ℂ) (1 / D) := by
          rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg ht_pos.le]
          exact ht.2.trans_lt hR_invD
        have hden_ne : z + (t : ℂ) ≠ 0 := fun h0 ↦ by
          have hzt : z = -(t : ℂ) := eq_neg_of_add_eq_zero_left h0
          rw [hzt] at hz
          rcases hz with hre | him
          · simp at hre; linarith
          · simp at him
        have h1 : ContinuousAt (fun s : ℝ ↦ κ ((q : ℂ) ^ 2 * (s : ℂ))) t :=
          ((hκ_cont.continuousAt (Complex.isOpen_slitPlane.mem_nhds hqt_slit)).comp
            (continuousAt_const.mul continuousAt_id :
              ContinuousAt (fun w : ℂ ↦ (q : ℂ) ^ 2 * w) (t : ℂ))).comp
            Complex.continuous_ofReal.continuousAt
        have h2 : ContinuousAt (fun s : ℝ ↦ uSol (q : ℂ) a b (-(s : ℂ))) t :=
          (((hu_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hnt_ball)).continuousAt).comp
            (continuous_neg.continuousAt : ContinuousAt (fun w : ℂ ↦ -w) (t : ℂ))).comp
            Complex.continuous_ofReal.continuousAt
        have h3 : ContinuousAt (fun s : ℝ ↦ z + (s : ℂ)) t :=
          continuousAt_const.add Complex.continuous_ofReal.continuousAt
        exact ((h1.mul h2).div h3 hden_ne).continuousWithinAt
      have hsub : (∫ x in a_x..x_R, F_t (Real.exp x) * Real.exp x) = ∫ t in ρ..R, F_t t := by
        have hFt_int : IntervalIntegrable F_t volume ρ R :=
          hFt_cont.intervalIntegrable_of_Icc (hρz.le.trans hzR.le)
        have hL_cont :
            ContinuousOn (fun x : ℝ ↦ F_t (Real.exp x) * Real.exp x) (Set.Icc a_x x_R) := by
          intro x hx
          have hexp_mem : Real.exp x ∈ Set.Icc ρ R :=
            ⟨(Real.exp_log hρ0).symm.le.trans (Real.exp_le_exp.mpr hx.1),
             (Real.exp_le_exp.mpr hx.2).trans (Real.exp_log hR_pos).le⟩
          exact ((hFt_cont _ hexp_mem).comp Real.continuous_exp.continuousWithinAt
            fun u (hu : u ∈ Set.Icc a_x x_R) ↦
              ⟨(Real.exp_log hρ0).symm.le.trans (Real.exp_le_exp.mpr hu.1),
               (Real.exp_le_exp.mpr hu.2).trans (Real.exp_log hR_pos).le⟩).mul
            (Complex.continuous_ofReal.comp Real.continuous_exp).continuousWithinAt
        have hL_int :
            IntervalIntegrable (fun x : ℝ ↦ F_t (Real.exp x) * Real.exp x) volume a_x x_R :=
          hL_cont.intervalIntegrable_of_Icc ha_le_R
        have hre := intervalIntegral.integral_comp_mul_deriv'
          (f := Real.exp) (f' := Real.exp) (a := a_x) (b := x_R) (g := fun t ↦ (F_t t).re)
          (fun x _ ↦ Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
          ((Complex.continuous_re.comp_continuousOn hFt_cont).mono fun t ht ↦ by
            rcases ht with ⟨x, hx, rfl⟩
            rw [Set.uIcc_of_le ha_le_R] at hx
            exact ⟨(Real.exp_log hρ0).symm.trans_le (Real.exp_le_exp.mpr hx.1),
              (Real.exp_le_exp.mpr hx.2).trans (Real.exp_log hR_pos).le⟩)
        have him := intervalIntegral.integral_comp_mul_deriv'
          (f := Real.exp) (f' := Real.exp) (a := a_x) (b := x_R) (g := fun t ↦ (F_t t).im)
          (fun x _ ↦ Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
          ((Complex.continuous_im.comp_continuousOn hFt_cont).mono fun t ht ↦ by
            rcases ht with ⟨x, hx, rfl⟩
            rw [Set.uIcc_of_le ha_le_R] at hx
            exact ⟨(Real.exp_log hρ0).symm.trans_le (Real.exp_le_exp.mpr hx.1),
              (Real.exp_le_exp.mpr hx.2).trans (Real.exp_log hR_pos).le⟩)
        rw [Real.exp_log hρ0, Real.exp_log hR_pos] at hre him
        have hL_re : (fun x : ℝ ↦ Complex.reCLM (F_t (Real.exp x) * (Real.exp x : ℂ))) =
            fun x : ℝ ↦ ((fun t ↦ (F_t t).re) ∘ Real.exp) x * Real.exp x := funext fun x ↦ by
          rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]; rfl
        have hL_im : (fun x : ℝ ↦ Complex.imCLM (F_t (Real.exp x) * (Real.exp x : ℂ))) =
            fun x : ℝ ↦ ((fun t ↦ (F_t t).im) ∘ Real.exp) x * Real.exp x := funext fun x ↦ by
          rw [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_add]; rfl
        apply Complex.ext
        · change Complex.reCLM (∫ x in a_x..x_R, F_t (Real.exp x) * Real.exp x) =
              Complex.reCLM (∫ t in ρ..R, F_t t)
          rw [← Complex.reCLM.intervalIntegral_comp_comm hL_int,
            ← Complex.reCLM.intervalIntegral_comp_comm hFt_int, hL_re]
          exact hre
        · change Complex.imCLM (∫ x in a_x..x_R, F_t (Real.exp x) * Real.exp x) =
              Complex.imCLM (∫ t in ρ..R, F_t t)
          rw [← Complex.imCLM.intervalIntegral_comp_comm hL_int,
            ← Complex.imCLM.intervalIntegral_comp_comm hFt_int, hL_im]
          exact him
      rw [hJ₀_eq, intervalIntegral.integral_const_mul, hsub]
    rw [h_sub_int] at h_dom
    refine h_dom.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀0] with ε hε
    have h1 := ((hside_int ε hε.1 hε.2.le (-1) (by norm_num)).mono (Set.uIcc_of_le ha_le_R).subset)
    have h2 := ((hside_int ε hε.1 hε.2.le 1 (by norm_num)).mono (Set.uIcc_of_le ha_le_R).subset)
    have h1' : ContinuousOn (fun x : ℝ ↦
        y (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I)) *
          Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) /
          (Complex.exp ((x : ℂ) + (-(Real.pi - ε) : ℝ) * Complex.I) - z)) (Set.uIcc a_x x_R) := by
      simpa [neg_one_mul] using h1
    have h2' : ContinuousOn (fun x : ℝ ↦
        y (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I)) *
          Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I) /
          (Complex.exp ((x : ℂ) + ((Real.pi - ε) : ℝ) * Complex.I) - z)) (Set.uIcc a_x x_R) := by
      simpa [one_mul] using h2
    change (∫ x in a_x..x_R, _ - _) = _
    exact intervalIntegral.integral_sub h1'.intervalIntegrable h2'.intervalIntegrable
  have hrect_ρ : ∀ ρ : ℝ, 0 < ρ → ρ < ‖z‖ →
      y z = stokesMult (q : ℂ) a b *
          (∫ t in ρ..R, κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))) +
        (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), y t / (t - z)) -
        (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, ρ), y t / (t - z)) := by
    intro ρ hρ0 hρz
    have hr_lim := tendsto_circleIntegral_of_slitPlane hR_pos hR hCy hy_diff hy_le hzR.ne' hε₀0
      hε₀_lt_pi
    have hl_lim := tendsto_circleIntegral_of_slitPlane hρ0 (hρz.trans (hzR.trans hR)) hCy hy_diff
      (fun {w} hw hw_norm ↦ hy_le hw (hw_norm.trans (hρz.le.trans hzR.le))) hρz.ne hε₀0 hε₀_lt_pi
    have hc_lim := hcut_lim ρ hρ0 hρz
    have h_all := (hc_lim.add (hr_lim.sub hl_lim)).congr' (by
      filter_upwards [Ioo_mem_nhdsGT hε₀0] with ε hε
      exact hrect_step ρ hρ0 hρz ε hε.1 hε.2.le)
    have heq_2pi :
        2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b *
            (∫ t in ρ..R,
              κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))) +
          ((∮ t in C(0, R), y t / (t - z)) - (∮ t in C(0, ρ), y t / (t - z))) =
        2 * Real.pi * Complex.I * y z :=
      tendsto_nhds_unique h_all tendsto_const_nhds
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ h2pi_ne
    calc 2 * Real.pi * Complex.I * y z
        = 2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b *
              (∫ t in ρ..R,
                κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))) +
            ((∮ t in C(0, R), y t / (t - z)) - (∮ t in C(0, ρ), y t / (t - z))) :=
          heq_2pi.symm
      _ = 2 * Real.pi * Complex.I *
            (stokesMult (q : ℂ) a b *
                (∫ t in ρ..R,
                  κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))) +
              (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), y t / (t - z)) -
              (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, ρ), y t / (t - z))) := by
          field_simp [h2pi_ne]; ring
  let F_t : ℝ → ℂ := fun t ↦
    κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))
  have hFt_bd : ∀ t ∈ Set.Ioo (0 : ℝ) R,
      ‖F_t t‖ ≤ C_κ * C_u / (‖z‖ * Real.sin ((Real.pi - |z.arg|) / 4)) := fun t ht ↦ by
    have hlow : ‖z‖ * Real.sin ((Real.pi - |z.arg|) / 4) ≤ ‖z + (t : ℂ)‖ := by
      have h1 := ray_sub_z_lower_bound hz le_rfl hδz0 1 (by norm_num) (Real.log t)
      have hexp : Complex.exp ((Real.log t : ℂ) + ((1 * (Real.pi - 0) : ℝ) : ℂ) * Complex.I) =
          -(t : ℂ) := by
        rw [sub_zero, one_mul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht.1,
          Complex.exp_pi_mul_I, mul_neg_one]
      rw [hexp, neg_sub_left, norm_neg] at h1
      simpa [add_comm] using h1
    have hκ_bd_t : ‖κ ((q : ℂ) ^ 2 * (t : ℂ))‖ ≤ C_κ := by
      simpa [Complex.ofReal_pow, Complex.ofReal_mul] using
        hκ_le (q ^ 2 * t) (mul_pos (sq_pos_of_pos hq0) ht.1)
    dsimp [F_t]; rw [norm_div, norm_mul]
    exact div_le_div₀ (by positivity)
      (mul_le_mul hκ_bd_t (hu_le t ht.1.le ht.2.le) (norm_nonneg _) hCκ) hc_ray_pos hlow
  have hFt_meas : AEStronglyMeasurable F_t (volume.restrict (Set.Ioo (0 : ℝ) R)) := by
    have hcont : ContinuousOn F_t (Set.Ioo (0 : ℝ) R) := fun t ht ↦ by
      have hqt_slit : (q : ℂ) ^ 2 * (t : ℂ) ∈ Complex.slitPlane :=
        Or.inl (by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
          exact mul_pos (sq_pos_of_pos hq0) ht.1)
      have hnt_ball : -(t : ℂ) ∈ Metric.ball (0 : ℂ) (1 / D) := by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2.trans hR_invD
      have hden_ne : z + (t : ℂ) ≠ 0 := fun h0 ↦ by
        have hzt : z = -(t : ℂ) := eq_neg_of_add_eq_zero_left h0
        rw [hzt] at hz
        rcases hz with hre | him
        · simp at hre; linarith [ht.1]
        · simp at him
      have h1 : ContinuousAt (fun s : ℝ ↦ κ ((q : ℂ) ^ 2 * (s : ℂ))) t :=
        ((hκ_cont.continuousAt (Complex.isOpen_slitPlane.mem_nhds hqt_slit)).comp
          (continuousAt_const.mul continuousAt_id :
            ContinuousAt (fun w : ℂ ↦ (q : ℂ) ^ 2 * w) (t : ℂ))).comp
          Complex.continuous_ofReal.continuousAt
      have h2 : ContinuousAt (fun s : ℝ ↦ uSol (q : ℂ) a b (-(s : ℂ))) t :=
        (((hu_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hnt_ball)).continuousAt).comp
          (continuous_neg.continuousAt : ContinuousAt (fun w : ℂ ↦ -w) (t : ℂ))).comp
          Complex.continuous_ofReal.continuousAt
      have h3 : ContinuousAt (fun s : ℝ ↦ z + (s : ℂ)) t :=
        continuousAt_const.add Complex.continuous_ofReal.continuousAt
      exact ((h1.mul h2).div h3 hden_ne).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hFt_lim : Tendsto (fun ρ : ℝ ↦ ∫ t in ρ..R, F_t t) (𝓝[>] 0)
      (𝓝 (∫ t in Set.Ioo (0 : ℝ) R, F_t t)) := by
    have h_dom : Tendsto (fun ρ : ℝ ↦
        ∫ t in Set.Ioo (0 : ℝ) R, (Set.Ioc ρ R).indicator F_t t)
        (𝓝[>] 0) (𝓝 (∫ t in Set.Ioo (0 : ℝ) R, F_t t)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ C_κ * C_u / (‖z‖ * Real.sin ((Real.pi - |z.arg|) / 4)))
        ?_ ?_ ?_ ?_
      · filter_upwards with ρ; exact hFt_meas.indicator measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT hz_pos] with ρ _
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases hm : t ∈ Set.Ioc ρ R
        · rw [Set.indicator_of_mem hm]; exact hFt_bd t ht
        · rw [Set.indicator_of_notMem hm, norm_zero]; positivity
      · exact integrableOn_const (by simp [Real.volume_Ioo])
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hmem_ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc ρ R := by
          filter_upwards [Ioo_mem_nhdsGT ht.1] with ρ hρ
          exact ⟨hρ.2, ht.2.le⟩
        exact tendsto_const_nhds.congr' (hmem_ev.mono fun ρ hm ↦ (Set.indicator_of_mem hm F_t).symm)
    refine h_dom.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hz_pos] with ρ hρ
    have hρR : ρ ≤ R := (hρ.2.trans hzR).le
    have hsub_t : Set.Ioc ρ R ⊆ Set.Ioc (0 : ℝ) R := fun t ht ↦ ⟨lt_trans hρ.1 ht.1, ht.2⟩
    rw [MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr hsub_t, ← intervalIntegral.integral_of_le hρR]
  have hcirc_rho_zero : Tendsto (fun ρ : ℝ ↦
      (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, ρ), y t / (t - z))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun ρ : ℝ ↦ C_y * ρ / (‖z‖ - ρ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun ρ : ℝ ↦ C_y * ρ / (‖z‖ - ρ)) 0 :=
        (continuousAt_const.mul continuousAt_id).div (continuousAt_const.sub continuousAt_id)
          (by simpa using hz_pos.ne')
      simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hz_pos)] with ρ hρ
    have hρz : ρ < ‖z‖ := hρ.2.trans (half_lt_self hz_pos)
    have hcirc_bd : ‖∮ t in C(0, ρ), y t / (t - z)‖ ≤
        (2 * Real.pi) * (C_y * ρ / (‖z‖ - ρ)) := by
      let F_ρ : ℝ → ℂ := fun θ ↦
        Complex.I * (y (circleMap 0 ρ θ) * circleMap 0 ρ θ / (circleMap 0 ρ θ - z))
      let F_ρ' : ℝ → ℂ := fun θ ↦ if θ = Real.pi then 0 else F_ρ θ
      have hcm_per : ∀ θ : ℝ, circleMap 0 ρ (θ + 2 * Real.pi) = circleMap 0 ρ θ := fun θ ↦ by
        simp [circleMap, add_mul, Complex.exp_add]
      have hF_per : Function.Periodic F_ρ (2 * Real.pi) := fun θ ↦ by
        simp [F_ρ, hcm_per]
      have hcirc_eq : (∮ t in C(0, ρ), y t / (t - z)) = ∫ θ in (-Real.pi)..Real.pi, F_ρ' θ := by
        rw [circleIntegral]
        have hper_eq := hF_per.intervalIntegral_add_eq 0 (-Real.pi)
        rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper_eq
        have h_congr : (∫ θ in (0 : ℝ)..2 * Real.pi,
            deriv (circleMap 0 ρ) θ • (y (circleMap 0 ρ θ) / (circleMap 0 ρ θ - z))) =
            ∫ θ in (0 : ℝ)..2 * Real.pi, F_ρ θ := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          rw [deriv_circleMap, smul_eq_mul]
          dsimp [F_ρ]; ring
        rw [h_congr, hper_eq]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_iff.mpr (by simp : volume {θ : ℝ | ¬ θ ≠ Real.pi} = 0)] with θ hθ _
        simp [F_ρ', hθ]
      rw [hcirc_eq]
      have hint_bd : ‖∫ θ in (-Real.pi)..Real.pi, F_ρ' θ‖ ≤
          (C_y * ρ / (‖z‖ - ρ)) * |Real.pi - (-Real.pi)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        by_cases hpi : θ = Real.pi
        · simp only [F_ρ', hpi, ↓reduceIte, norm_zero]
          exact div_nonneg (mul_nonneg hCy hρ.1.le) (sub_pos.mpr hρz).le
        · have hc_norm : ‖circleMap 0 ρ θ‖ = ρ := by simp [norm_circleMap_zero, abs_of_pos hρ.1]
          have hden : ‖z‖ - ρ ≤ ‖circleMap 0 ρ θ - z‖ := by
            have htri := norm_sub_norm_le z (circleMap 0 ρ θ)
            rw [hc_norm, norm_sub_rev] at htri; exact htri
          have hθ_lt : |θ| < Real.pi := abs_lt.mpr ⟨hθ.1, lt_of_le_of_ne hθ.2 hpi⟩
          have hc_eq : circleMap 0 ρ θ = Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * Complex.I) := by
            rw [circleMap, zero_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ.1]
          have hc_slit : circleMap 0 ρ θ ∈ Complex.slitPlane := by
            rw [hc_eq]; exact Complex.openSector_subset_slitPlane le_rfl
              (exp_mem_openSector_of_im_lt_ch
                (by simpa [Complex.add_im, Complex.mul_im] using hθ_lt))
          have hy_bd_θ : ‖y (circleMap 0 ρ θ)‖ ≤ C_y :=
            hy_le hc_slit (hc_norm.le.trans (hρz.le.trans hzR.le))
          dsimp [F_ρ', F_ρ]
          simp only [hpi, ↓reduceIte]
          rw [norm_mul, Complex.norm_I, one_mul, norm_div, norm_mul, hc_norm]
          exact div_le_div₀ (mul_nonneg hCy hρ.1.le)
            (mul_le_mul_of_nonneg_right hy_bd_θ hρ.1.le) (sub_pos.mpr hρz) hden
      refine hint_bd.trans_eq ?_
      rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]; ring
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    calc (2 * Real.pi)⁻¹ * ‖∮ t in C(0, ρ), y t / (t - z)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (C_y * ρ / (‖z‖ - ρ))) :=
          mul_le_mul_of_nonneg_left hcirc_bd (by positivity)
      _ = C_y * ρ / (‖z‖ - ρ) := by field_simp [Real.pi_ne_zero]
  have hlim_fin : Tendsto (fun ρ : ℝ ↦
      stokesMult (q : ℂ) a b * (∫ t in ρ..R, F_t t) +
        (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), y t / (t - z)) -
        (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, ρ), y t / (t - z)))
      (𝓝[>] 0)
      (𝓝 (stokesMult (q : ℂ) a b * (∫ t in Set.Ioo (0 : ℝ) R, F_t t) +
        (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), y t / (t - z)) - 0)) :=
    ((tendsto_const_nhds.mul hFt_lim).add tendsto_const_nhds).sub hcirc_rho_zero
  have hfin := tendsto_nhds_unique (hlim_fin.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hz_pos] with ρ hρ
    exact (hrect_ρ ρ hρ.1 hρ.2).symm)) tendsto_const_nhds
  simpa [F_t, sub_zero] using hfin.symm

/-- Cauchy–Heine integral representation `\eqref{MB}` for $y_E(z)$ on
$\{z \in \mathbb{C} \setminus (-\infty, 0] \mid \|z\| < R\}$ with $R < q / D$:
$$y_E(z) = K(q) \int_0^R \frac{\kappa_E(q^2 t)\, u(-t)}{z + t}\,dt
  + \frac{1}{2\pi i} \oint_{|t|=R} \frac{y_E(t)}{t - z}\,dt.$$ -/
theorem ySolE_eq_cauchyHeine {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hzR : ‖z‖ < R) (hR : R < q / D) :
    ySolE q a b z = cauchyHeineE q a b R z := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz)
  have hR_pos : 0 < R := hz_pos.trans hzR
  have hα0 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hα_lt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨C_κ, hCκ, hκ_bd⟩ := kappaE_superpoly_bound (θ := Real.pi / 2) hq0 hq1 hα0.le hα_lt 0
  rw [cauchyHeineE_def]
  refine ySol_eq_cauchyHeine_of_components hq0 hq1 hM hD hsum hz hzR hR
    (ySolE q a b) (ySolRotE q a b) (kappaE q)
    (differentiableOn_ySolE_slitPlane hq0 hq1 hM hD hsum)
    (norm_ySolE_le_of_slitPlane hq0 hq1 hM hD hR_pos hR hsum)
    (differentiableOn_ySolRotE hq0 hq1 hM hD hα0 hα_lt hsum)
    (fun {w} hw0 hw_pi hw_rad ↦ ySolRotE_eq_ySolE hq0 hq1 hM hD hα0 hα_lt hsum hw0 hw_pi hw_rad)
    (fun {w₀} hw_lo hw_hi hα_lo hw_rad ↦
      ySolE_sub_ySolRotE hq0 hq1 hM hD hα_lt hsum hw_lo hw_hi hα_lo hw_rad)
    (differentiableOn_kappaE_slitPlane hq0 hq1).continuousOn
    ⟨C_κ, hCκ, fun x hx ↦ by
      have hx_mem : (x : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
        Complex.ofReal_mem_openSector hx hα0
      simpa using (hκ_bd (x : ℂ) hx_mem).trans (by
        have h1 : (1 : ℝ) ≤ (1 + ‖(x : ℂ)‖) ^ 2 := by
          have : 0 ≤ ‖(x : ℂ)‖ := norm_nonneg _
          nlinarith
        exact div_le_self hCκ h1)⟩

/-- Cauchy–Heine integral representation `\eqref{MB}` for $y_\theta(z)$ on
$\{z \in \mathbb{C} \setminus (-\infty, 0] \mid \|z\| < R\}$ with $R < q / D$:
$$y_\theta(z) = K(q) \int_0^R \frac{\kappa_\theta(q^2 t)\, u(-t)}{z + t}\,dt
  + \frac{1}{2\pi i} \oint_{|t|=R} \frac{y_\theta(t)}{t - z}\,dt.$$ -/
theorem ySolTheta_eq_cauchyHeine {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hzR : ‖z‖ < R) (hR : R < q / D) :
    ySolTheta q a b z = cauchyHeineTheta q a b R z := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz)
  have hR_pos : 0 < R := hz_pos.trans hzR
  have hα0 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hα_lt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨C_κ, hCκ, hκ_bd⟩ := kappaTheta_superpoly_bound (θ := Real.pi / 2) hq0 hq1 hα0 hα_lt 0
  rw [cauchyHeineTheta_def]
  refine ySol_eq_cauchyHeine_of_components hq0 hq1 hM hD hsum hz hzR hR
    (ySolTheta q a b) (ySolRotTheta q a b) (kappaTheta q)
    (differentiableOn_ySolTheta_slitPlane hq0 hq1 hM hD hsum)
    (norm_ySolTheta_le_of_slitPlane hq0 hq1 hM hD hR_pos hR hsum)
    (differentiableOn_ySolRotTheta hq0 hq1 hM hD hα0 hα_lt hsum)
    (fun {w} hw0 hw_pi hw_rad ↦
      ySolRotTheta_eq_ySolTheta hq0 hq1 hM hD hα0 hα_lt hsum hw0 hw_pi hw_rad)
    (fun {w₀} hw_lo hw_hi hα_lo hw_rad ↦
      ySolTheta_sub_ySolRotTheta hq0 hq1 hM hD hα_lt hsum hw_lo hw_hi hα_lo hw_rad)
    (differentiableOn_kappaTheta_slitPlane hq0 hq1).continuousOn
    ⟨C_κ, hCκ, fun x hx ↦ by
      have hx_mem : (x : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
        Complex.ofReal_mem_openSector hx hα0
      simpa using (hκ_bd (x : ℂ) hx_mem).trans (by
        have h1 : (1 : ℝ) ≤ (1 + ‖(x : ℂ)‖) ^ 2 := by
          have : 0 ≤ ‖(x : ℂ)‖ := norm_nonneg _
          nlinarith
        exact div_le_self hCκ h1)⟩

end CauchyHeine

end Papers.arxiv_2611_12688

