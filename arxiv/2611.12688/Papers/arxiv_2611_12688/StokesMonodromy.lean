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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.StokesConnection

import PaperLib.Analysis.Asymptotics.SectorCauchy
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2611_12688.CoeffBounds
import Papers.arxiv_2611_12688.ExactSolutions
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.HyperterminantsAndStokes
import Papers.arxiv_2611_12688.RemainderAndStokes
import Papers.arxiv_2611_12688.ThetaIdentities

/-!
# Stokes Multiplier Convergence, Solution Monodromy, and Slit-Plane Holomorphicity (§1.3, §6)

This module formalizes:
* `summable_norm_stokesMult_term` and `summable_stokesMult_term`: convergence of the Stokes
  multiplier $K(q)$ (`\eqref{Kq}`),
* `norm_vHyperRotE_le`, `norm_vHyperRotTheta_le`: uniform strip bounds on the rotated-ray
  hyperterminants `vHyperRotE` and `vHyperRotTheta`,
* `differentiableOn_ySolRotE`, `differentiableOn_ySolRotTheta`, `ySolRotE_eq_ySolE`,
  `ySolRotTheta_eq_ySolTheta`: holomorphicity and coincidence on the upper strip,
* `ySolRotE_sub_ySolE`, `ySolE_sub_ySolRotE`, `ySolRotTheta_sub_ySolTheta`,
  `ySolTheta_sub_ySolRotTheta`: solution monodromy across the branch cut (`\eqref{connection}`,
  `\eqref{connectionsimple}`),
* `differentiableOn_ySolE_slitPlane`, `differentiableOn_ySolTheta_slitPlane`, and uniform
  boundedness near $0$ (`norm_ySolE_le_of_slitPlane`, `norm_ySolTheta_le_of_slitPlane`).
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

/-! ### §6 Convergence of the Stokes Multiplier (`\eqref{Kq}`) -/

section StokesMultiplier

/-- Absolute convergence of the Stokes multiplier series
$K(q) = \sum_{n=0}^\infty \alpha_n (-1)^n q^{\frac{1}{2} n (n - 5)}$. -/
theorem summable_norm_stokesMult_term {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    Summable fun n : ℕ ↦
      ‖alphaCoeff (q : ℂ) a b n * (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2)‖ := by
  obtain ⟨N, hN⟩ :=
    exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * D)) hq1
  have hgeom : Summable fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
  refine (summable_nat_add_iff (2 * N + 6)).mp ?_
  refine (hgeom.comp_injective (add_left_injective (2 * N + 6))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  set n : ℕ := k + (2 * N + 6)
  have hn_ge : 2 * N + 6 ≤ n := Nat.le_add_left _ _
  have hα := norm_alphaCoeff_le_of_sum_bound hD.le hsum n
  obtain ⟨p, hp⟩ := Int.even_mul_pred_self (n : ℤ)
  have hdiv : ((n : ℤ) * ((n : ℤ) - 5)) / 2 = p - 2 * (n : ℤ) := by
    rw [show (n : ℤ) * ((n : ℤ) - 5) = 2 * (p - 2 * (n : ℤ)) by linarith,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have hp_ge : ((N + 2 : ℕ) : ℤ) * (n : ℤ) ≤ p := by
    have h1 : 2 * ((N + 2 : ℕ) : ℤ) + 1 ≤ (n : ℤ) - 1 := by omega
    have h2 : (2 * ((N + 2 : ℕ) : ℤ) + 1) * (n : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
      nlinarith [Int.natCast_nonneg n]
    have h3 : 2 * (((N + 2 : ℕ) : ℤ) * (n : ℤ)) ≤ (2 * ((N + 2 : ℕ) : ℤ) + 1) * (n : ℤ) := by
      nlinarith [Int.natCast_nonneg n]
    linarith
  have hexp_ge : ((N * n : ℕ) : ℤ) ≤ p - 2 * (n : ℤ) := by push_cast at hp_ge ⊢; linarith
  have hq_le : q ^ (p - 2 * (n : ℤ)) ≤ q ^ (N * n) := by
    rw [← zpow_natCast q (N * n)]
    exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp_ge
  have hqN : q ^ N * D ≤ 1 / 2 := by
    calc q ^ N * D ≤ (1 / (2 * D)) * D := mul_le_mul_of_nonneg_right hN.le hD.le
      _ = 1 / 2 := by field_simp [hD.ne']
  have hpow_le : q ^ (N * n) * D ^ n ≤ (1 / 2 : ℝ) ^ n := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hqN n
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, norm_zpow,
    Complex.norm_real, Real.norm_of_nonneg hq0.le, hdiv]
  calc ‖alphaCoeff (q : ℂ) a b n‖ * q ^ (p - 2 * (n : ℤ))
      ≤ (M * D ^ n) * q ^ (N * n) := mul_le_mul hα hq_le (zpow_nonneg hq0.le _) (by positivity)
    _ = M * (q ^ (N * n) * D ^ n) := by ring
    _ ≤ M * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow_le hM

/-- Convergence of the Stokes multiplier series `stokesMult q a b`. -/
theorem summable_stokesMult_term {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    Summable fun n : ℕ ↦
      alphaCoeff (q : ℂ) a b n * (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) :=
  (summable_norm_stokesMult_term hq0 hq1 hM hD hsum).of_norm

end StokesMultiplier

/-! ### §6 Uniform Bounds and Holomorphicity of Rotated Continuations (`ySolRotE`,
  `ySolRotTheta`) -/

section RotatedContinuations

private lemma exp_mem_openSector_of_im_lt_m {θ : ℝ} {ζ : ℂ} (hζ : |ζ.im| < θ) :
    Complex.exp ζ ∈ Complex.openSector θ := by
  have hsplit : Complex.exp ζ =
      ((Real.exp ζ.re : ℝ) : ℂ) * Complex.exp ((ζ.im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im ζ]
    rw [Complex.exp_add, Complex.ofReal_exp]
  rw [hsplit]
  exact (Complex.ofReal_mul_mem_openSector_iff (Real.exp_pos ζ.re)).mpr
    (Complex.exp_mul_I_mem_openSector hζ)

private lemma one_add_ray_mul_q_exp_lower_m {q α δ : ℝ} (hq0 : 0 < q) (hδ0 : 0 < δ)
    (hδ : δ < Real.pi) {w : ℂ} (hw_lo : α - Real.pi + δ < w.im)
    (hw_hi : w.im < Real.pi + α - δ) {s : ℝ} (hs : 0 < s) :
    Real.sin (δ / 2) ≤
      ‖1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w‖ := by
  have hprod : (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w =
      ((s * q * Real.exp w.re : ℝ) : ℂ) *
        Complex.exp (((w.im - α : ℝ) : ℂ) * Complex.I) := by
    have hexp_w : Complex.exp w =
        ((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.re_add_im w]
      rw [Complex.exp_add, Complex.ofReal_exp]
    rw [hexp_w]
    calc (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) *
          (((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I))
        = ((s * q * Real.exp w.re : ℝ) : ℂ) *
            (Complex.exp ((w.im : ℂ) * Complex.I) * Complex.exp (-Complex.I * (α : ℂ))) := by
          push_cast; ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hmem : (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w ∈
      Complex.openSector (Real.pi - δ) := by
    rw [hprod, Complex.ofReal_mul_mem_openSector_iff (mul_pos (mul_pos hs hq0) (Real.exp_pos _))]
    exact Complex.exp_mul_I_mem_openSector (abs_lt.mpr ⟨by linarith, by linarith⟩)
  exact one_add_mul_lower_bound_of_mem_openSector hδ0 hδ hmem

private lemma norm_vHyperRot_le_of_kappa {q α δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : |α| < Real.pi) (hδ0 : 0 < δ) (hδ : δ < Real.pi)
    {κ : ℂ → ℂ} (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (C_P : ℝ) (hCP : 0 ≤ C_P)
    (hκ_bd : ∀ s : ℝ, 0 < s →
      ‖κ ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)))‖ ≤
        C_P * Real.exp (-(α ^ 2) / (2 * Real.log q)) * (kappaE q (s : ℂ)).re)
    (n : ℕ) {w : ℂ} (hw_lo : α - Real.pi + δ < w.im) (hw_hi : w.im < Real.pi + α - δ) :
    ‖(q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * Complex.exp ((n : ℂ) * w) *
        ∫ s in Set.Ioi (0 : ℝ),
          ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
            κ ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) /
            (1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
            Complex.exp (-Complex.I * (α : ℂ))‖ ≤
      (C_P * Real.exp (-(α ^ 2) / (2 * Real.log q)) / Real.sin (δ / 2)) *
        q ^ (-(n : ℤ)) * ‖Complex.exp w‖ ^ n := by
  set e : ℂ := Complex.exp (-Complex.I * (α : ℂ))
  have he_eq : e = Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by
    dsimp [e]; congr 1; push_cast; ring
  have he_norm : ‖e‖ = 1 := by rw [he_eq]; exact Complex.norm_exp_ofReal_mul_I (-α)
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith)
  set C_k : ℝ := C_P * Real.exp (-(α ^ 2) / (2 * Real.log q)) / Real.sin (δ / 2)
  have hCk_nn : 0 ≤ C_k := by positivity
  obtain ⟨hker_int, hker_val⟩ := integrableOn_Ioi_zpow_kappaE_scaled hq0 hq1 one_pos n
  simp_rw [div_one] at hker_int hker_val
  have hdom_int : IntegrableOn
      (fun s : ℝ ↦ C_k * (s ^ ((n : ℤ) - 1) * (kappaE q (s : ℂ)).re)) (Set.Ioi (0 : ℝ)) :=
    hker_int.const_mul C_k
  have hdom_val : (∫ s in Set.Ioi (0 : ℝ), C_k * (s ^ ((n : ℤ) - 1) * (kappaE q (s : ℂ)).re)) =
      C_k * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) := by
    rw [MeasureTheory.integral_const_mul]
    simpa [one_pow, one_mul] using congrArg (C_k * ·) hker_val
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦
      ((s : ℂ) * e) ^ ((n : ℤ) - 1) * κ ((s : ℂ) * e) /
        (1 + (s : ℂ) * e * (q : ℂ) * Complex.exp w) * e) (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (fun s : ℝ ↦
        ((s : ℂ) * e) ^ ((n : ℤ) - 1) * κ ((s : ℂ) * e) /
          (1 + (s : ℂ) * e * (q : ℂ) * Complex.exp w) * e) (Set.Ioi 0) := by
      intro s hs
      have hs_pos : 0 < s := Set.mem_Ioi.mp hs
      have hsr_slit : (s : ℂ) * e ∈ Complex.slitPlane := by
        refine Complex.openSector_subset_slitPlane (by linarith : (|α| + Real.pi) / 2 ≤ Real.pi) ?_
        rw [Complex.ofReal_mul_mem_openSector_iff hs_pos, he_eq]
        exact Complex.exp_mul_I_mem_openSector (by rw [abs_neg]; linarith)
      have hden_ne : 1 + (s : ℂ) * e * (q : ℂ) * Complex.exp w ≠ 0 := by
        have hlow := one_add_ray_mul_q_exp_lower_m hq0 hδ0 hδ hw_lo hw_hi hs_pos
        intro h0; rw [h0, norm_zero] at hlow; linarith
      have hd_mul : DifferentiableAt ℂ (fun x : ℂ ↦ x * e) (s : ℂ) :=
        differentiableAt_fun_id.mul_const e
      have hd_num :=
        (hd_mul.zpow (m := (n : ℤ) - 1) (Or.inl (Complex.slitPlane_ne_zero hsr_slit))).mul
          ((hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hsr_slit)).comp (s : ℂ)
            hd_mul)
      have hd_den := ((hd_mul.mul_const (q : ℂ)).mul_const (Complex.exp w)).const_add 1
      exact ((hd_num.div hd_den hden_ne).mul_const e).continuousAt.comp_continuousWithinAt
        Complex.continuous_ofReal.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
      ‖((s : ℂ) * e) ^ ((n : ℤ) - 1) * κ ((s : ℂ) * e) /
          (1 + (s : ℂ) * e * (q : ℂ) * Complex.exp w) * e‖ ≤
        C_k * (s ^ ((n : ℤ) - 1) * (kappaE q (s : ℂ)).re) := fun s hs ↦ by
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    have hlow := one_add_ray_mul_q_exp_lower_m hq0 hδ0 hδ hw_lo hw_hi hs_pos
    have hnorm_sr : ‖((s : ℂ) * e) ^ ((n : ℤ) - 1)‖ = s ^ ((n : ℤ) - 1) := by
      rw [norm_zpow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, he_norm, mul_one]
    have hre_nn := (kappaE_ofReal_pos_re_nonneg hq0 hq1 hs_pos).1
    rw [norm_mul, he_norm, mul_one, norm_div, norm_mul, hnorm_sr, div_eq_mul_inv]
    calc s ^ ((n : ℤ) - 1) * ‖κ ((s : ℂ) * e)‖ *
          ‖1 + (s : ℂ) * e * (q : ℂ) * Complex.exp w‖⁻¹
        ≤ s ^ ((n : ℤ) - 1) * (C_P * Real.exp (-(α ^ 2) / (2 * Real.log q)) *
            (kappaE q (s : ℂ)).re) * (Real.sin (δ / 2))⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hκ_bd s hs_pos) (zpow_nonneg hs_pos.le _))
            (inv_anti₀ hsin_pos hlow) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = C_k * (s ^ ((n : ℤ) - 1) * (kappaE q (s : ℂ)).re) := by dsimp [C_k]; ring
  have hnorm_int : IntegrableOn (fun s : ℝ ↦
      ‖((s : ℂ) * e) ^ ((n : ℤ) - 1) * κ ((s : ℂ) * e) /
        (1 + (s : ℂ) * e * (q : ℂ) * Complex.exp w) * e‖) (Set.Ioi (0 : ℝ)) :=
    (hdom_int.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi hpt)).norm
  have hint_le : ‖∫ s in Set.Ioi (0 : ℝ),
      ((s : ℂ) * e) ^ ((n : ℤ) - 1) * κ ((s : ℂ) * e) /
        (1 + (s : ℂ) * e * (q : ℂ) * Complex.exp w) * e‖ ≤
      C_k * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) :=
    (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.setIntegral_mono_on hnorm_int hdom_int measurableSet_Ioi hpt).trans_eq
        hdom_val)
  have hexp_n : ‖Complex.exp ((n : ℂ) * w)‖ = ‖Complex.exp w‖ ^ n := by
    rw [Complex.exp_nat_mul, norm_pow]
  have hq_exp : q ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) =
      q ^ (-(n : ℤ)) := by
    rw [← zpow_add₀ hq0.ne']
    congr 1
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self (n : ℤ)
    rw [show (n : ℤ) * ((n : ℤ) - 3) = 2 * (k - (n : ℤ)) by linarith,
      Int.mul_ediv_cancel_left _ two_ne_zero,
      show (n : ℤ) * ((n : ℤ) - 1) = 2 * k by linarith,
      Int.mul_ediv_cancel_left _ two_ne_zero]; ring
  rw [norm_mul, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le, hexp_n]
  calc q ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * ‖Complex.exp w‖ ^ n * ‖∫ s in Set.Ioi (0 : ℝ), _‖
      ≤ q ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * ‖Complex.exp w‖ ^ n *
          (C_k * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C_k * (q ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) *
          q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))) * ‖Complex.exp w‖ ^ n := by ring
    _ = C_k * q ^ (-(n : ℤ)) * ‖Complex.exp w‖ ^ n := by rw [hq_exp]

/-- Uniform strip bound on `vHyperRotE`: for $|\alpha| < \pi$, $0 < \delta < \pi$, and
$\alpha - \pi + \delta < \mathrm{Im}(w) < \pi + \alpha - \delta$,
$\|v_{n,E}^{(\alpha)}(w)\| \le \frac{\exp(-\alpha^2/(2\ln q))}{\sin(\delta/2)} q^{-n} \|e^w\|^n$. -/
theorem norm_vHyperRotE_le_of_abs {q α δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα : |α| < Real.pi)
    (hδ0 : 0 < δ) (hδ : δ < Real.pi) (n : ℕ) {w : ℂ}
    (hw_lo : α - Real.pi + δ < w.im) (hw_hi : w.im < Real.pi + α - δ) :
    ‖vHyperRotE q n α w‖ ≤
      (Real.exp (-(α ^ 2) / (2 * Real.log q)) / Real.sin (δ / 2)) *
        q ^ (-(n : ℤ)) * ‖Complex.exp w‖ ^ n := by
  rw [vHyperRotE_def]
  have hbd := norm_vHyperRot_le_of_kappa hq0 hq1 hα hδ0 hδ
    (differentiableOn_kappaE_slitPlane hq0 hq1) 1 zero_le_one (fun s hs ↦ by
      have he : (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) =
          Complex.exp (((-α : ℝ) : ℂ) * Complex.I) * (s : ℂ) := by push_cast; ring
      rw [he, norm_kappaE_mul_exp_I_of_pos hq0 hq1 hs (by rw [abs_neg]; exact hα),
        neg_sq, one_mul]) n hw_lo hw_hi
  simpa using hbd

/-- Uniform strip bound on `vHyperRotE`: for $0 < \alpha < \pi$, $0 < \delta < \pi$, and
$\alpha - \pi + \delta < \mathrm{Im}(w) < \pi + \alpha - \delta$,
$\|v_{n,E}^{(\alpha)}(w)\| \le \frac{\exp(-\alpha^2/(2\ln q))}{\sin(\delta/2)} q^{-n} \|e^w\|^n$. -/
theorem norm_vHyperRotE_le {q α δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα0 : 0 < α)
    (hα : α < Real.pi) (hδ0 : 0 < δ) (hδ : δ < Real.pi) (n : ℕ) {w : ℂ}
    (hw_lo : α - Real.pi + δ < w.im) (hw_hi : w.im < Real.pi + α - δ) :
    ‖vHyperRotE q n α w‖ ≤
      (Real.exp (-(α ^ 2) / (2 * Real.log q)) / Real.sin (δ / 2)) *
        q ^ (-(n : ℤ)) * ‖Complex.exp w‖ ^ n :=
  norm_vHyperRotE_le_of_abs hq0 hq1 (abs_lt.mpr ⟨by linarith [Real.pi_pos], hα⟩) hδ0 hδ n
    hw_lo hw_hi

/-- Uniform strip bound on `vHyperRotTheta`: for $|\alpha| < \pi$ and $0 < \delta < \pi$, there
exists $C_\theta > 0$ (depending only on $q, \alpha, \delta$) such that for all $n$ and
$\alpha - \pi + \delta < \mathrm{Im}(w) < \pi + \alpha - \delta$,
$\|v_{n,\theta}^{(\alpha)}(w)\| \le C_\theta q^{-n} \|e^w\|^n$. -/
theorem norm_vHyperRotTheta_le_of_abs {q α δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα : |α| < Real.pi)
    (hδ0 : 0 < δ) (hδ : δ < Real.pi) :
    ∃ C_θ : ℝ, 0 < C_θ ∧ ∀ (n : ℕ) {w : ℂ},
      α - Real.pi + δ < w.im → w.im < Real.pi + α - δ →
      ‖vHyperRotTheta q n α w‖ ≤ C_θ * q ^ (-(n : ℤ)) * ‖Complex.exp w‖ ^ n := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  set z_ray : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hz_ray : z_ray ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane le_rfl (Complex.exp_mul_I_mem_openSector hα)
  obtain ⟨C_P, hCP_pos, hCP⟩ := inv_qPeriodicP_div_bound_ofReal_pos hq0 hq1 hz_ray
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith)
  refine ⟨C_P * Real.exp (-(α ^ 2) / (2 * Real.log q)) / Real.sin (δ / 2), by positivity,
    fun n w hw_lo hw_hi ↦ ?_⟩
  rw [vHyperRotTheta_def]
  refine norm_vHyperRot_le_of_kappa hq0 hq1 hα hδ0 hδ
    (differentiableOn_kappaTheta_slitPlane hq0 hq1) C_P hCP_pos.le (fun s hs ↦ ?_) n hw_lo hw_hi
  have hsr_div : (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) = (s : ℂ) / z_ray := by
    dsimp [z_ray]; rw [div_eq_mul_inv, ← Complex.exp_neg]; congr 2; ring
  have hsr_slit : (s : ℂ) / z_ray ∈ Complex.slitPlane := slitPlane_ofReal_div_mem hs hz_ray
  have hsr_ne : (s : ℂ) / z_ray ≠ 0 := Complex.slitPlane_ne_zero hsr_slit
  have hth_ne : qThetaFn (q : ℂ) ((s : ℂ) / z_ray) ≠ 0 :=
    qThetaFn_ne_zero hq_norm hsr_ne (slitPlane_ne_neg_qpow hq0 hsr_slit)
  have hke := kappaE_eq_kappaTheta_mul_qPeriodicP hq0 hq1 hsr_ne hth_ne
  have hp_ne : qPeriodicP q ((s : ℂ) / z_ray) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hke; exact kappaE_ne_zero hq0 hq1 hsr_ne hke
  have hkt : kappaTheta q ((s : ℂ) / z_ray) =
      (qPeriodicP q ((s : ℂ) / z_ray))⁻¹ * kappaE q ((s : ℂ) / z_ray) := by
    rw [hke]; field_simp [hp_ne]
  have he_norm : ‖kappaE q ((s : ℂ) / z_ray)‖ =
      Real.exp (-(α ^ 2) / (2 * Real.log q)) * (kappaE q (s : ℂ)).re := by
    have h1 : (s : ℂ) / z_ray = Complex.exp (((-α : ℝ) : ℂ) * Complex.I) * (s : ℂ) := by
      rw [← hsr_div]; push_cast; ring
    rw [h1, norm_kappaE_mul_exp_I_of_pos hq0 hq1 hs (by rw [abs_neg]; exact hα), neg_sq]
  rw [hsr_div, hkt, norm_mul, he_norm, mul_assoc]
  exact mul_le_mul_of_nonneg_right (hCP s hs)
    (mul_nonneg (Real.exp_pos _).le (kappaE_ofReal_pos_re_nonneg hq0 hq1 hs).1)

/-- Uniform strip bound on `vHyperRotTheta`: for $0 < \alpha < \pi$ and $0 < \delta < \pi$, there
exists $C_\theta > 0$ (depending only on $q, \alpha, \delta$) such that for all $n$ and
$\alpha - \pi + \delta < \mathrm{Im}(w) < \pi + \alpha - \delta$,
$\|v_{n,\theta}^{(\alpha)}(w)\| \le C_\theta q^{-n} \|e^w\|^n$. -/
theorem norm_vHyperRotTheta_le {q α δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα0 : 0 < α)
    (hα : α < Real.pi) (hδ0 : 0 < δ) (hδ : δ < Real.pi) :
    ∃ C_θ : ℝ, 0 < C_θ ∧ ∀ (n : ℕ) {w : ℂ},
      α - Real.pi + δ < w.im → w.im < Real.pi + α - δ →
      ‖vHyperRotTheta q n α w‖ ≤ C_θ * q ^ (-(n : ℤ)) * ‖Complex.exp w‖ ^ n :=
  norm_vHyperRotTheta_le_of_abs hq0 hq1 (abs_lt.mpr ⟨by linarith [Real.pi_pos], hα⟩) hδ0 hδ

private lemma differentiableOn_uSol_of_sum_bound {q M D : ℝ} (hD : 0 < D) {a b : ℕ → ℂ}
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

private lemma differentiableOn_ySolRot_of_strip {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) (_hα : |α| < Real.pi) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (v : ℕ → ℂ → ℂ)
    (hv_diff : ∀ n : ℕ,
      DifferentiableOn ℂ (v n) {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α})
    (hv_bd : ∀ δ : ℝ, 0 < δ → δ < Real.pi →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) {w : ℂ},
        α - Real.pi + δ < w.im → w.im < Real.pi + α - δ →
        ‖v n w‖ ≤ C * q ^ (-(n : ℤ)) * ‖Complex.exp w‖ ^ n) :
    DifferentiableOn ℂ (fun w : ℂ ↦ uSol (q : ℂ) a b (Complex.exp w) *
        ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * v n w)
      {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α ∧ ‖Complex.exp w‖ < q / D} := by
  intro w₀ hw₀
  have hw₀_lo : α - Real.pi < w₀.im := hw₀.1
  have hw₀_hi : w₀.im < Real.pi + α := hw₀.2.1
  have hw₀_rad : ‖Complex.exp w₀‖ < q / D := hw₀.2.2
  set δ : ℝ := min (min (w₀.im - (α - Real.pi)) (Real.pi + α - w₀.im) / 2) (Real.pi / 2)
  have hδ0 : 0 < δ := lt_min (half_pos (lt_min (by linarith) (by linarith))) (half_pos Real.pi_pos)
  have hδ_lt : δ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  obtain ⟨C, _, hC⟩ := hv_bd δ hδ0 hδ_lt
  let R₁ : ℝ := (‖Complex.exp w₀‖ + q / D) / 2
  have hR₁_lo : ‖Complex.exp w₀‖ < R₁ := by dsimp [R₁]; linarith
  have hR₁_hi : R₁ < q / D := by dsimp [R₁]; linarith
  have hnhds_im : ∀ᶠ w in 𝓝 w₀, α - Real.pi + δ < w.im ∧ w.im < Real.pi + α - δ := by
    have hlo : α - Real.pi + δ < w₀.im := by
      have h1 : 2 * δ ≤ w₀.im - (α - Real.pi) := by
        calc 2 * δ ≤ min (w₀.im - (α - Real.pi)) (Real.pi + α - w₀.im) := by
              linarith [min_le_left (min (w₀.im - (α - Real.pi)) (Real.pi + α - w₀.im) / 2)
                (Real.pi / 2)]
          _ ≤ w₀.im - (α - Real.pi) := min_le_left _ _
      linarith
    have hhi : w₀.im < Real.pi + α - δ := by
      have h1 : 2 * δ ≤ Real.pi + α - w₀.im := by
        calc 2 * δ ≤ min (w₀.im - (α - Real.pi)) (Real.pi + α - w₀.im) := by
              linarith [min_le_left (min (w₀.im - (α - Real.pi)) (Real.pi + α - w₀.im) / 2)
                (Real.pi / 2)]
          _ ≤ Real.pi + α - w₀.im := min_le_right _ _
      linarith
    exact Filter.Eventually.and
      (IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_im) hlo)
      (IsOpen.mem_nhds (isOpen_lt Complex.continuous_im continuous_const) hhi)
  have hnhds_rad : ∀ᶠ w in 𝓝 w₀, ‖Complex.exp w‖ < R₁ :=
    IsOpen.mem_nhds (isOpen_lt Complex.continuous_exp.norm continuous_const) hR₁_lo
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp (hnhds_im.and hnhds_rad)
  set U : Set ℂ := Metric.ball w₀ r
  have hU_sub : U ⊆ {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α} := fun w hw ↦
    ⟨by linarith [(hr hw).1.1], by linarith [(hr hw).1.2]⟩
  have hU_rad : ∀ w ∈ U, ‖Complex.exp w‖ < q / D := fun w hw ↦ (hr hw).2.trans hR₁_hi
  have hu_diff : DifferentiableOn ℂ (fun w : ℂ ↦ uSol (q : ℂ) a b (Complex.exp w)) U :=
    (differentiableOn_uSol_of_sum_bound hD hsum).comp Complex.differentiable_exp.differentiableOn
      fun w hw ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        exact (hU_rad w hw).trans_le (by
          rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hD.le) hq1.le)
  have hDRq : D * R₁ / q < 1 := (div_lt_one hq0).mpr (by
    calc D * R₁ < D * (q / D) := mul_lt_mul_of_pos_left hR₁_hi hD
      _ = q := mul_div_cancel₀ q hD.ne')
  have h_sum_u : Summable fun n : ℕ ↦ M * C * (D * R₁ / q) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hDRq).mul_left (M * C)
  have htsum_diff : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * v n w) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm h_sum_u (fun n ↦ ?_) Metric.isOpen_ball
      fun n w hw ↦ ?_
    · exact ((hv_diff n).mono hU_sub).const_mul _
    · have hα_bd := norm_alphaCoeff_le_of_sum_bound hD.le hsum n
      have hvw := hC n (hr hw).1.1 (hr hw).1.2
      have hexp_pow : ‖Complex.exp w‖ ^ n ≤ R₁ ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) (hr hw).2.le n
      have hpow_eq : (D * R₁ / q) ^ n = D ^ n * R₁ ^ n * (q ^ n)⁻¹ := by
        rw [div_pow, mul_pow, div_eq_mul_inv]
      rw [norm_mul]
      calc ‖alphaCoeff (q : ℂ) a b n‖ * ‖v n w‖
          ≤ (M * D ^ n) * (C * q ^ (-(n : ℤ)) * R₁ ^ n) :=
            mul_le_mul hα_bd (hvw.trans (mul_le_mul_of_nonneg_left hexp_pow (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = M * C * (D ^ n * R₁ ^ n * (q ^ n)⁻¹) := by rw [zpow_neg, zpow_natCast]; ring
        _ = M * C * (D * R₁ / q) ^ n := by rw [hpow_eq]
  exact ((hu_diff.mul htsum_diff).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))).differentiableWithinAt

/-- Analyticity of `ySolRotE q a b α` on the strip
$\{\alpha - \pi < \mathrm{Im}(w) < \pi + \alpha \mid \|e^w\| < q / D\}$ ($|\alpha| < \pi$). -/
theorem differentiableOn_ySolRotE_of_abs {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (hα : |α| < Real.pi) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    DifferentiableOn ℂ (ySolRotE q a b α)
      {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α ∧ ‖Complex.exp w‖ < q / D} := by
  have heq : ySolRotE q a b α = fun w : ℂ ↦
      uSol (q : ℂ) a b (Complex.exp w) * ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * vHyperRotE q n α w :=
    funext (ySolRotE_def q a b α)
  rw [heq]
  exact differentiableOn_ySolRot_of_strip hq0 hq1 hM hD hα hsum (vHyperRotE q · α)
    (fun n ↦ differentiableOn_vHyperRotE_of_abs hq0 hq1 hα n)
    (fun δ hδ0 hδ ↦ ⟨_, div_nonneg (Real.exp_pos _).le
      (Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith)).le,
      fun n w hw_lo hw_hi ↦ norm_vHyperRotE_le_of_abs hq0 hq1 hα hδ0 hδ n hw_lo hw_hi⟩)

/-- Analyticity of `ySolRotE q a b α` on the strip
$\{\alpha - \pi < \mathrm{Im}(w) < \pi + \alpha \mid \|e^w\| < q / D\}$. -/
theorem differentiableOn_ySolRotE {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (hα0 : 0 < α) (hα : α < Real.pi) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    DifferentiableOn ℂ (ySolRotE q a b α)
      {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α ∧ ‖Complex.exp w‖ < q / D} :=
  differentiableOn_ySolRotE_of_abs hq0 hq1 hM hD (abs_lt.mpr ⟨by linarith [Real.pi_pos], hα⟩) hsum

/-- Analyticity of `ySolRotTheta q a b α` on the strip
$\{\alpha - \pi < \mathrm{Im}(w) < \pi + \alpha \mid \|e^w\| < q / D\}$ ($|\alpha| < \pi$). -/
theorem differentiableOn_ySolRotTheta_of_abs {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) (hα : |α| < Real.pi) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    DifferentiableOn ℂ (ySolRotTheta q a b α)
      {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α ∧ ‖Complex.exp w‖ < q / D} := by
  have heq : ySolRotTheta q a b α = fun w : ℂ ↦
      uSol (q : ℂ) a b (Complex.exp w) *
        ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * vHyperRotTheta q n α w :=
    funext (ySolRotTheta_def q a b α)
  rw [heq]
  exact differentiableOn_ySolRot_of_strip hq0 hq1 hM hD hα hsum (vHyperRotTheta q · α)
    (fun n ↦ differentiableOn_vHyperRotTheta_of_abs hq0 hq1 hα n)
    (fun δ hδ0 hδ ↦ by
      obtain ⟨C, hC0, hC⟩ := norm_vHyperRotTheta_le_of_abs hq0 hq1 hα hδ0 hδ
      exact ⟨C, hC0.le, fun n w hw_lo hw_hi ↦ hC n hw_lo hw_hi⟩)

/-- Analyticity of `ySolRotTheta q a b α` on the strip
$\{\alpha - \pi < \mathrm{Im}(w) < \pi + \alpha \mid \|e^w\| < q / D\}$. -/
theorem differentiableOn_ySolRotTheta {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (hα0 : 0 < α) (hα : α < Real.pi) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    DifferentiableOn ℂ (ySolRotTheta q a b α)
      {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α ∧ ‖Complex.exp w‖ < q / D} :=
  differentiableOn_ySolRotTheta_of_abs hq0 hq1 hM hD
    (abs_lt.mpr ⟨by linarith [Real.pi_pos], hα⟩) hsum

/-- Coincidence `ySolRotE q a b α w = ySolE q a b (Complex.exp w)` on the upper half of the
principal strip $\{0 < \mathrm{Im}(w) < \pi \mid \|e^w\| < q / D\}$. -/
theorem ySolRotE_eq_ySolE {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M) (hD : 0 < D)
    (hα0 : 0 < α) (hα : α < Real.pi) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w : ℂ} (hw0 : 0 < w.im) (hw_pi : w.im < Real.pi) (hw_rad : ‖Complex.exp w‖ < q / D) :
    ySolRotE q a b α w = ySolE q a b (Complex.exp w) := by
  have hzw : Complex.exp w ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane le_rfl
      (exp_mem_openSector_of_im_lt_m (abs_lt.mpr ⟨by linarith, hw_pi⟩))
  rw [ySolRotE_def, ySolE_eq_uSol_mul_tsum_vHyperE hq0 hq1 hM hD hsum hzw hw_rad]
  congr 1
  exact tsum_congr fun n ↦ by rw [vHyperRotE_eq_vHyperE hq0 hq1 hα0 hα n hw0 hw_pi]

/-- Coincidence `ySolRotTheta q a b α w = ySolTheta q a b (Complex.exp w)` on the upper half of
the principal strip $\{0 < \mathrm{Im}(w) < \pi \mid \|e^w\| < q / D\}$. -/
theorem ySolRotTheta_eq_ySolTheta {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (hα0 : 0 < α) (hα : α < Real.pi) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w : ℂ} (hw0 : 0 < w.im) (hw_pi : w.im < Real.pi) (hw_rad : ‖Complex.exp w‖ < q / D) :
    ySolRotTheta q a b α w = ySolTheta q a b (Complex.exp w) := by
  have hzw : Complex.exp w ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane le_rfl
      (exp_mem_openSector_of_im_lt_m (abs_lt.mpr ⟨by linarith, hw_pi⟩))
  rw [ySolRotTheta_def, ySolTheta_eq_uSol_mul_tsum_vHyperTheta hq0 hq1 hM hD hsum hzw hw_rad]
  congr 1
  exact tsum_congr fun n ↦ by rw [vHyperRotTheta_eq_vHyperTheta hq0 hq1 hα0 hα n hw0 hw_pi]

private lemma norm_exp_mul_kappa_le_m {α : ℝ} (hα : |α| < Real.pi) {κ : ℂ → ℂ}
    (hκ_bd : ∀ {θ : ℝ}, 0 < θ → θ < Real.pi → ∀ k : ℤ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ, ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : ℂ, |ζ.im| ≤ |α| →
      ‖Complex.exp ((n : ℂ) * ζ) * κ (Complex.exp ζ)‖ ≤ C * Real.exp (-|ζ.re|) := by
  set θ : ℝ := (|α| + Real.pi) / 2
  have hθ0 : 0 < θ := by dsimp [θ]; linarith [abs_nonneg α, Real.pi_pos]
  obtain ⟨C₁, hC₁, hbd1⟩ := hκ_bd hθ0 (by dsimp [θ]; linarith) ((n : ℤ) + 1)
  obtain ⟨C₂, hC₂, hbd2⟩ := hκ_bd hθ0 (by dsimp [θ]; linarith) ((n : ℤ) - 1)
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun ζ hζ ↦ ?_⟩
  have hmem : Complex.exp ζ ∈ Complex.openSector θ :=
    exp_mem_openSector_of_im_lt_m (hζ.trans_lt (by dsimp [θ]; linarith))
  have hexp0 : Complex.exp ζ ≠ 0 := Complex.exp_ne_zero ζ
  have hexp_n : Complex.exp ((n : ℂ) * ζ) = (Complex.exp ζ) ^ (n : ℤ) := by
    rw [zpow_natCast, ← Complex.exp_nat_mul]
  have hdenom : (1 : ℝ) ≤ (1 + ‖Complex.exp ζ‖) ^ 2 := by
    rw [Complex.norm_exp]; nlinarith [Real.exp_pos ζ.re]
  rcases le_total 0 ζ.re with hre | hre
  · have heq : Complex.exp ((n : ℂ) * ζ) * κ (Complex.exp ζ) =
        (Complex.exp ζ)⁻¹ * ((Complex.exp ζ) ^ ((n : ℤ) + 1) * κ (Complex.exp ζ)) := by
      rw [hexp_n, zpow_add_one₀ hexp0]; field_simp [hexp0]
    rw [heq, norm_mul, norm_inv, Complex.norm_exp, ← Real.exp_neg, abs_of_nonneg hre]
    calc Real.exp (-ζ.re) * ‖(Complex.exp ζ) ^ ((n : ℤ) + 1) * κ (Complex.exp ζ)‖
        ≤ Real.exp (-ζ.re) * (C₁ / (1 + ‖Complex.exp ζ‖) ^ 2) := by gcongr; exact hbd1 _ hmem
      _ ≤ Real.exp (-ζ.re) * C₁ := by gcongr; exact div_le_self hC₁ hdenom
      _ ≤ max C₁ C₂ * Real.exp (-ζ.re) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have heq : Complex.exp ((n : ℂ) * ζ) * κ (Complex.exp ζ) =
        Complex.exp ζ * ((Complex.exp ζ) ^ ((n : ℤ) - 1) * κ (Complex.exp ζ)) := by
      rw [hexp_n, ← mul_assoc, ← zpow_one_add₀ hexp0, add_sub_cancel]
    rw [heq, norm_mul, Complex.norm_exp, abs_of_nonpos hre, neg_neg]
    calc Real.exp ζ.re * ‖(Complex.exp ζ) ^ ((n : ℤ) - 1) * κ (Complex.exp ζ)‖
        ≤ Real.exp ζ.re * (C₂ / (1 + ‖Complex.exp ζ‖) ^ 2) := by gcongr; exact hbd2 _ hmem
      _ ≤ Real.exp ζ.re * C₂ := by gcongr; exact div_le_self hC₂ hdenom
      _ ≤ max C₁ C₂ * Real.exp ζ.re := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma integrable_exp_neg_abs_m : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp x) (Set.Iic 0) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext x; simp
    have h0 := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun x : ℝ ↦ Real.exp (-x)) (s := Set.Ioi 0)
    rw [hpre] at h0
    exact ((h0.mpr hpos).congr_fun (fun x _ ↦ by simp) measurableSet_Iio).congr_set_ae
      Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact (hneg.congr_fun (fun x hx ↦ by rw [abs_of_nonpos (Set.mem_Iic.mp hx), neg_neg])
    measurableSet_Iic).union
    (hpos.congr_fun (fun x hx ↦ by rw [abs_of_pos (Set.mem_Ioi.mp hx)]) measurableSet_Ioi)

private lemma integral_ray_eq_integral_real_m {q α : ℝ} {κ : ℂ → ℂ} (n : ℕ) (w : ℂ) :
    (∫ s in Set.Ioi (0 : ℝ),
      ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
        κ ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) /
        (1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
        Complex.exp (-Complex.I * (α : ℂ))) =
      ∫ x : ℝ,
        Complex.exp ((n : ℂ) * ((x : ℂ) - Complex.I * (α : ℂ))) *
          κ (Complex.exp ((x : ℂ) - Complex.I * (α : ℂ))) /
          (1 + (q : ℂ) * Complex.exp (w + ((x : ℂ) - Complex.I * (α : ℂ)))) := by
  have him : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ Real.exp_pos u, fun ht ↦ ⟨Real.log t, Real.exp_log ht⟩⟩
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun s : ℝ ↦
      ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
        κ ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) /
        (1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
        Complex.exp (-Complex.I * (α : ℂ)))
  rw [him, Measure.restrict_univ] at hcov; rw [hcov]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hexp_eq : (Real.exp x : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) =
      Complex.exp ((x : ℂ) - Complex.I * (α : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, sub_eq_add_neg]; congr 1; ring
  have hpow : (Complex.exp ((x : ℂ) - Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
      Complex.exp ((x : ℂ) - Complex.I * (α : ℂ)) =
      Complex.exp ((n : ℂ) * ((x : ℂ) - Complex.I * (α : ℂ))) := by
    rw [← zpow_add_one₀ (Complex.exp_ne_zero _), sub_add_cancel, zpow_natCast,
      ← Complex.exp_nat_mul]
  dsimp only; rw [abs_of_pos (Real.exp_pos x), Complex.real_smul, hexp_eq]
  rw [show (Real.exp x : ℂ) * (Complex.exp ((x : ℂ) - Complex.I * (α : ℂ)) ^ ((n : ℤ) - 1) *
      κ (Complex.exp ((x : ℂ) - Complex.I * (α : ℂ))) /
      (1 + Complex.exp ((x : ℂ) - Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
      Complex.exp (-Complex.I * (α : ℂ))) =
    (Complex.exp ((x : ℂ) - Complex.I * (α : ℂ)) ^ ((n : ℤ) - 1) *
        ((Real.exp x : ℂ) * Complex.exp (-Complex.I * (α : ℂ)))) *
      κ (Complex.exp ((x : ℂ) - Complex.I * (α : ℂ))) /
      (1 + (q : ℂ) * (Complex.exp w * Complex.exp ((x : ℂ) - Complex.I * (α : ℂ)))) by ring,
    hexp_eq, hpow, Complex.exp_add]

private lemma integrable_G_line_m {q α θ_w : ℝ} (hq0 : 0 < q) (hα : |α| < Real.pi)
    (hθ_w : θ_w < Real.pi) {κ : ℂ → ℂ} (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (hκ_bd : ∀ {θ : ℝ}, 0 < θ → θ < Real.pi → ∀ k : ℤ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ, ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (n : ℕ) (w : ℂ) (y : ℝ) (hy : |y| ≤ |α|) (hwy : |(w.im + y)| ≤ θ_w) :
    Integrable (fun x : ℝ ↦
      Complex.exp ((n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) *
        κ (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)) /
        (1 + (q : ℂ) * Complex.exp (w + ((x : ℂ) + (y : ℂ) * Complex.I)))) := by
  set δ : ℝ := (Real.pi - θ_w) / 2
  have hδ0 : 0 < δ := half_pos (sub_pos.mpr hθ_w)
  have hδ : δ < Real.pi := by have : 0 ≤ θ_w := (abs_nonneg _).trans hwy; dsimp [δ]; linarith
  have hsin_pos : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨C, _, hC⟩ := norm_exp_mul_kappa_le_m hα hκ_bd n
  have hden_ge : ∀ x : ℝ,
      Real.sin (δ / 2) ≤ ‖1 + (q : ℂ) * Complex.exp (w + ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by
    intro x
    have him : |(w + ((x : ℂ) + (y : ℂ) * Complex.I)).im| < Real.pi - δ := by
      rw [show (w + ((x : ℂ) + (y : ℂ) * Complex.I)).im = w.im + y by simp [Complex.mul_im]]
      exact hwy.trans_lt (by dsimp [δ]; linarith)
    exact one_add_mul_lower_bound_of_mem_openSector hδ0 hδ
      ((Complex.ofReal_mul_mem_openSector_iff hq0).mpr (exp_mem_openSector_of_im_lt_m him))
  have hcont : Continuous (fun x : ℝ ↦
      Complex.exp ((n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) *
        κ (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)) /
        (1 + (q : ℂ) * Complex.exp (w + ((x : ℂ) + (y : ℂ) * Complex.I)))) := by
    rw [continuous_iff_continuousAt]; intro x
    have hζ_slit : Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane (by linarith [hα] : (|α| + Real.pi) / 2 ≤ Real.pi)
        (exp_mem_openSector_of_im_lt_m (by
          simpa [Complex.add_im, Complex.mul_im] using
            hy.trans_lt (by linarith : |α| < (|α| + Real.pi) / 2)))
    have hden_ne : 1 + (q : ℂ) * Complex.exp (w + ((x : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
      intro h0; have h := hden_ge x; rw [h0, norm_zero] at h; linarith
    have hd1 : DifferentiableAt ℂ (fun ζ : ℂ ↦ ζ + (y : ℂ) * Complex.I) (x : ℂ) :=
      differentiableAt_fun_id.add_const _
    have hd_num := ((hd1.const_mul (n : ℂ)).cexp).mul
      ((hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hζ_slit)).comp (x : ℂ)
        hd1.cexp)
    have hd_den := (((hd1.const_add w).cexp).const_mul (q : ℂ)).const_add 1
    exact (hd_num.div hd_den hden_ne).continuousAt.comp Complex.continuous_ofReal.continuousAt
  refine (integrable_exp_neg_abs_m.const_mul (C / Real.sin (δ / 2))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have him : |((x : ℂ) + (y : ℂ) * Complex.I).im| ≤ |α| := by
    simpa [Complex.add_im, Complex.mul_im] using hy
  rw [norm_div, div_eq_mul_inv]
  calc ‖Complex.exp ((n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) *
          κ (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I))‖ *
        ‖1 + (q : ℂ) * Complex.exp (w + ((x : ℂ) + (y : ℂ) * Complex.I))‖⁻¹
      ≤ (C * Real.exp (-|x|)) * (Real.sin (δ / 2))⁻¹ :=
        mul_le_mul (by simpa using hC _ him) (inv_anti₀ hsin_pos (hden_ge x))
          (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    _ = C / Real.sin (δ / 2) * Real.exp (-|x|) := by ring

private lemma vHyperRot_eq_vHyper_of_kappa_neg {q α : ℝ} (hq0 : 0 < q) (hα : -Real.pi < α)
    (hα0 : α < 0) {κ : ℂ → ℂ} (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (hκ_bd : ∀ {θ : ℝ}, 0 < θ → θ < Real.pi → ∀ k : ℤ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ, ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (n : ℕ) {w : ℂ} (hw_pi : -Real.pi < w.im) (hw0 : w.im < 0) :
    (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * Complex.exp ((n : ℂ) * w) *
        (∫ s in Set.Ioi (0 : ℝ),
          ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
            κ ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) /
            (1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
            Complex.exp (-Complex.I * (α : ℂ))) =
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        (∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ ((n : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * Complex.exp w)) / (1 + (t : ℂ))) := by
  have hα_abs : |α| < Real.pi := abs_lt.mpr ⟨hα, by linarith [Real.pi_pos]⟩
  have hzw_slit : Complex.exp w ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_m (abs_lt.mpr
      ⟨hw_pi, by linarith [Real.pi_pos]⟩))
  have hint0 : (∫ τ in Set.Ioi (0 : ℝ),
      (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * Complex.exp w)) =
      ∫ x : ℝ, Complex.exp ((n : ℂ) * (x : ℂ)) * κ (Complex.exp (x : ℂ)) /
        (1 + (q : ℂ) * Complex.exp (w + (x : ℂ))) := by
    simpa using integral_ray_eq_integral_real_m (q := q) (α := 0) (κ := κ) n w
  rw [zpow_mul_kappa_div_one_add_eq hq0 hκ_diff hκ_bd n hzw_slit,
    show (Complex.exp w) ^ n = Complex.exp ((n : ℂ) * w) from (Complex.exp_nat_mul w n).symm,
    integral_ray_eq_integral_real_m n w, hint0]
  congr 1
  set θ_w : ℝ := max (-w.im) (w.im - α)
  have hθ_w : θ_w < Real.pi := max_lt (by linarith) (by linarith)
  set δ : ℝ := (Real.pi - θ_w) / 2
  have hδ0 : 0 < δ := half_pos (sub_pos.mpr hθ_w)
  have hδ : δ < Real.pi := by have : 0 ≤ θ_w := le_max_of_le_left (by linarith); dsimp [δ]; linarith
  have hsin_pos : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let G : ℂ → ℂ := fun ζ ↦
    Complex.exp ((n : ℂ) * ζ) * κ (Complex.exp ζ) / (1 + (q : ℂ) * Complex.exp (w + ζ))
  have hG_diff : ∀ M : ℝ, 0 ≤ M →
      DifferentiableOn ℂ G (Set.uIcc (-M) M ×ℂ Set.uIcc 0 (-α)) := fun M _ ζ hζ ↦ by
    have hζ_im : ζ.im ∈ Set.Icc 0 (-α) := by
      have h := hζ.2; rwa [Set.uIcc_of_le (by linarith)] at h
    have hζ_slit : Complex.exp ζ ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane (by linarith [hα] : (-α + Real.pi) / 2 ≤ Real.pi)
        (exp_mem_openSector_of_im_lt_m
          ((abs_le.mpr ⟨by linarith [hζ_im.1], hζ_im.2⟩).trans_lt
            (by linarith : -α < (-α + Real.pi) / 2)))
    have hwζ_im : |(w + ζ).im| < Real.pi - δ := by
      rw [show (w + ζ).im = w.im + ζ.im from rfl, abs_lt]
      have hlo : -θ_w ≤ w.im + ζ.im := by
        have : -θ_w ≤ -(-w.im) := neg_le_neg (le_max_left _ _)
        linarith [hζ_im.1]
      have hhi : w.im + ζ.im ≤ θ_w := by linarith [le_max_right (-w.im) (w.im - α), hζ_im.2]
      dsimp [δ]; exact ⟨by linarith, by linarith⟩
    have hden_ne : 1 + (q : ℂ) * Complex.exp (w + ζ) ≠ 0 := by
      have hlow := one_add_mul_lower_bound_of_mem_openSector hδ0 hδ
        ((Complex.ofReal_mul_mem_openSector_iff hq0).mpr (exp_mem_openSector_of_im_lt_m hwζ_im))
      intro h0; rw [h0, norm_zero] at hlow; linarith
    have hd_num : DifferentiableAt ℂ
        (fun z ↦ Complex.exp ((n : ℂ) * z) * κ (Complex.exp z)) ζ :=
      ((differentiableAt_fun_id.const_mul (n : ℂ)).cexp).mul
        ((hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hζ_slit)).comp ζ
          Complex.differentiableAt_exp)
    have hd_den : DifferentiableAt ℂ (fun z ↦ 1 + (q : ℂ) * Complex.exp (w + z)) ζ :=
      (((differentiableAt_fun_id.const_add w).cexp).const_mul (q : ℂ)).const_add 1
    exact (hd_num.div hd_den hden_ne).differentiableWithinAt
  have hrect : ∀ M : ℝ, 0 ≤ M →
      ((∫ x : ℝ in (-M)..M, G ((x : ℂ) + (0 : ℝ) * Complex.I)) -
          (∫ x : ℝ in (-M)..M, G ((x : ℂ) + (-α : ℝ) * Complex.I))) +
        (Complex.I • (∫ y : ℝ in (0 : ℝ)..(-α), G ((M : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ in (0 : ℝ)..(-α), G ((-M : ℂ) + (y : ℂ) * Complex.I))) = 0 := by
    intro M hM
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      ((-M : ℂ) + (0 : ℝ) * Complex.I) ((M : ℂ) + (-α : ℝ) * Complex.I) (by
        simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hG_diff M hM)
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, add_sub_assoc] using hc
  have hint_bot : Integrable (fun x : ℝ ↦ G ((x : ℂ) + (0 : ℝ) * Complex.I)) :=
    integrable_G_line_m hq0 hα_abs hθ_w hκ_diff hκ_bd n w 0 (by simp [abs_nonneg α])
      (by rw [add_zero, abs_of_neg hw0]; exact le_max_left _ _)
  have hint_top : Integrable (fun x : ℝ ↦ G ((x : ℂ) + (-α : ℝ) * Complex.I)) :=
    integrable_G_line_m hq0 hα_abs hθ_w hκ_diff hκ_bd n w (-α) (by rw [abs_neg])
      (abs_le.mpr ⟨by linarith [le_max_left (-w.im) (w.im - α)],
        by linarith [le_max_right (-w.im) (w.im - α)]⟩)
  have hbot_lim := intervalIntegral_tendsto_integral hint_bot tendsto_neg_atTop_atBot tendsto_id
  have htop_lim := intervalIntegral_tendsto_integral hint_top tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨C₀, hC₀, hbd⟩ := norm_exp_mul_kappa_le_m hα_abs hκ_bd n
  have hvert_lim : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun M : ℝ ↦
        Complex.I • ∫ y in (0 : ℝ)..(-α), G ((sgn * M : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    have hnorm_lim : Tendsto (fun M : ℝ ↦
        ‖Complex.I • ∫ y in (0 : ℝ)..(-α), G ((sgn * M : ℂ) + (y : ℂ) * Complex.I)‖)
        atTop (𝓝 0) := by
      have h_upper : Tendsto (fun M : ℝ ↦ ((-α) * (C₀ / Real.sin (δ / 2))) * Real.exp (-M))
          atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
          ((-α) * (C₀ / Real.sin (δ / 2)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
      rw [norm_smul, Complex.norm_I, one_mul]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (C₀ / Real.sin (δ / 2)) *
          Real.exp (-M)) fun y hy ↦ ?_).trans_eq
        (by rw [sub_zero, abs_of_pos (by linarith : 0 < -α)]; ring)
      have hy_mem : y ∈ Set.Icc 0 (-α) := by
        rw [Set.uIoc_of_le (by linarith)] at hy; exact ⟨hy.1.le, hy.2⟩
      have him_le : |((sgn * M : ℂ) + (y : ℂ) * Complex.I).im| ≤ |α| := by
        simpa [Complex.add_im, Complex.mul_im, abs_of_neg hα0] using
          abs_le.mpr ⟨by linarith [hy_mem.1], hy_mem.2⟩
      have hre_abs : |((sgn * M : ℂ) + (y : ℂ) * Complex.I).re| = M := by
        simp [Complex.add_re, Complex.mul_re, abs_mul, hsgn, abs_of_nonneg hM]
      have hwζ_im : |(w + ((sgn * M : ℂ) + (y : ℂ) * Complex.I)).im| < Real.pi - δ := by
        rw [show (w + ((sgn * M : ℂ) + (y : ℂ) * Complex.I)).im = w.im + y by
          simp [Complex.add_im, Complex.mul_im], abs_lt]
        have hlo : -θ_w ≤ w.im + y := by
          have : -θ_w ≤ -(-w.im) := neg_le_neg (le_max_left _ _)
          linarith [hy_mem.1]
        have hhi : w.im + y ≤ θ_w := by linarith [le_max_right (-w.im) (w.im - α), hy_mem.2]
        dsimp [δ]; exact ⟨by linarith, by linarith⟩
      have hden_ge := one_add_mul_lower_bound_of_mem_openSector hδ0 hδ
        ((Complex.ofReal_mul_mem_openSector_iff hq0).mpr (exp_mem_openSector_of_im_lt_m hwζ_im))
      have hbd' : ‖Complex.exp ((n : ℂ) * ((sgn * M : ℂ) + (y : ℂ) * Complex.I)) *
            κ (Complex.exp ((sgn * M : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C₀ * Real.exp (-M) := by
        have h0 := hbd _ him_le; rwa [hre_abs] at h0
      dsimp [G]; rw [norm_div]
      exact (div_le_div₀ (by positivity) hbd' hsin_pos hden_ge).trans_eq (by ring)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
  have hvert1 : Tendsto (fun M : ℝ ↦
      Complex.I • ∫ y in (0 : ℝ)..(-α), G ((M : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using hvert_lim 1 (by norm_num)
  have hvert_neg1 : Tendsto (fun M : ℝ ↦
      Complex.I • ∫ y in (0 : ℝ)..(-α), G ((-M : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using hvert_lim (-1) (by norm_num)
  have hzero : ((∫ x : ℝ, G ((x : ℂ) + (0 : ℝ) * Complex.I)) -
      (∫ x : ℝ, G ((x : ℂ) + (-α : ℝ) * Complex.I))) + (0 - 0) = 0 :=
    tendsto_nhds_unique (((hbot_lim.sub htop_lim).add (hvert1.sub hvert_neg1)).congr'
      (Eventually.mono (eventually_ge_atTop 0) fun M hM ↦ hrect M hM)) tendsto_const_nhds
  have heq_int := (sub_eq_zero.mp (by simpa only [sub_zero, add_zero] using hzero)).symm
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans (heq_int.trans
    (integral_congr_ae (Eventually.of_forall fun x ↦ by simp [G])))
  dsimp [G]
  rw [show (x : ℂ) - Complex.I * (α : ℂ) = (x : ℂ) + (-α : ℝ) * Complex.I by push_cast; ring]

/-- Analytic identity `vHyperRotE q n α w = vHyperE q n (Complex.exp w)` on the lower half
of the principal strip $\{-\pi < \mathrm{Im}(w) < 0\}$ for $-\pi < \alpha < 0$. -/
theorem vHyperRotE_eq_vHyperE_neg {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα : -Real.pi < α)
    (hα0 : α < 0) (n : ℕ) {w : ℂ} (hw_pi : -Real.pi < w.im) (hw0 : w.im < 0) :
    vHyperRotE q n α w = vHyperE q n (Complex.exp w) := by
  rw [vHyperRotE_def, vHyperE_def]
  exact vHyperRot_eq_vHyper_of_kappa_neg hq0 hα hα0 (differentiableOn_kappaE_slitPlane hq0 hq1)
    (fun hθ0 hθ k ↦ kappaE_superpoly_bound hq0 hq1 hθ0.le hθ k) n hw_pi hw0

/-- Analytic identity `vHyperRotTheta q n α w = vHyperTheta q n (Complex.exp w)` on the lower
half of the principal strip $\{-\pi < \mathrm{Im}(w) < 0\}$ for $-\pi < \alpha < 0$. -/
theorem vHyperRotTheta_eq_vHyperTheta_neg {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : -Real.pi < α) (hα0 : α < 0) (n : ℕ) {w : ℂ} (hw_pi : -Real.pi < w.im)
    (hw0 : w.im < 0) :
    vHyperRotTheta q n α w = vHyperTheta q n (Complex.exp w) := by
  rw [vHyperRotTheta_def, vHyperTheta_def]
  exact vHyperRot_eq_vHyper_of_kappa_neg hq0 hα hα0
    (differentiableOn_kappaTheta_slitPlane hq0 hq1)
    (fun hθ0 hθ k ↦ kappaTheta_superpoly_bound hq0 hq1 hθ0 hθ k) n hw_pi hw0

/-- Coincidence `ySolRotE q a b α w = ySolE q a b (Complex.exp w)` on the lower half of the
principal strip $\{-\pi < \mathrm{Im}(w) < 0 \mid \|e^w\| < q / D\}$ for $-\pi < \alpha < 0$. -/
theorem ySolRotE_eq_ySolE_neg {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M) (hD : 0 < D)
    (hα : -Real.pi < α) (hα0 : α < 0) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w : ℂ} (hw_pi : -Real.pi < w.im) (hw0 : w.im < 0) (hw_rad : ‖Complex.exp w‖ < q / D) :
    ySolRotE q a b α w = ySolE q a b (Complex.exp w) := by
  have hzw : Complex.exp w ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane le_rfl
      (exp_mem_openSector_of_im_lt_m (abs_lt.mpr ⟨hw_pi, by linarith [Real.pi_pos]⟩))
  rw [ySolRotE_def, ySolE_eq_uSol_mul_tsum_vHyperE hq0 hq1 hM hD hsum hzw hw_rad]
  congr 1
  exact tsum_congr fun n ↦ by rw [vHyperRotE_eq_vHyperE_neg hq0 hq1 hα hα0 n hw_pi hw0]

/-- Coincidence `ySolRotTheta q a b α w = ySolTheta q a b (Complex.exp w)` on the lower half
of the principal strip $\{-\pi < \mathrm{Im}(w) < 0 \mid \|e^w\| < q / D\}$ for
$-\pi < \alpha < 0$. -/
theorem ySolRotTheta_eq_ySolTheta_neg {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (hα : -Real.pi < α) (hα0 : α < 0) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w : ℂ} (hw_pi : -Real.pi < w.im) (hw0 : w.im < 0) (hw_rad : ‖Complex.exp w‖ < q / D) :
    ySolRotTheta q a b α w = ySolTheta q a b (Complex.exp w) := by
  have hzw : Complex.exp w ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane le_rfl
      (exp_mem_openSector_of_im_lt_m (abs_lt.mpr ⟨hw_pi, by linarith [Real.pi_pos]⟩))
  rw [ySolRotTheta_def, ySolTheta_eq_uSol_mul_tsum_vHyperTheta hq0 hq1 hM hD hsum hzw hw_rad]
  congr 1
  exact tsum_congr fun n ↦ by rw [vHyperRotTheta_eq_vHyperTheta_neg hq0 hq1 hα hα0 n hw_pi hw0]

private lemma ySol_monodromy_of_v_sub {q M D C_rot C_v : ℝ} (hq0 : 0 < q) (_hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) (_hCrot : 0 ≤ C_rot) (_hCv : 0 ≤ C_v) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w₀ : ℂ} (hw_rad : ‖Complex.exp w₀‖ < q / D)
    {κ : ℂ → ℂ} {vRot v : ℕ → ℂ}
    (hvRot_bd : ∀ n : ℕ, ‖vRot n‖ ≤ C_rot * q ^ (-(n : ℤ)) * ‖Complex.exp w₀‖ ^ n)
    (hv_bd : ∀ n : ℕ, ‖v n‖ ≤ C_v * q ^ (-(n : ℤ)) * ‖Complex.exp w₀‖ ^ n)
    (hsub : ∀ n : ℕ, vRot n - v n =
      2 * Real.pi * Complex.I * (-1 : ℂ) ^ ((n : ℤ) - 1) *
        (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        κ (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2)) :
    uSol (q : ℂ) a b (Complex.exp w₀) * ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * vRot n -
        uSol (q : ℂ) a b (Complex.exp w₀) * ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * v n =
      -2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b *
        κ (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2) *
        uSol (q : ℂ) a b (Complex.exp w₀) := by
  have hDzq : D * ‖Complex.exp w₀‖ / q < 1 := (div_lt_one hq0).mpr (by
    calc D * ‖Complex.exp w₀‖ < D * (q / D) := mul_lt_mul_of_pos_left hw_rad hD
      _ = q := mul_div_cancel₀ q hD.ne')
  have hs_of : ∀ (C : ℝ), 0 ≤ C → ∀ (f : ℕ → ℂ),
      (∀ n : ℕ, ‖f n‖ ≤ C * q ^ (-(n : ℤ)) * ‖Complex.exp w₀‖ ^ n) →
      Summable fun n : ℕ ↦ alphaCoeff (q : ℂ) a b n * f n := fun C hC f hf ↦ by
    refine ((summable_geometric_of_lt_one (by positivity) hDzq).mul_left (M * C)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) |>.of_norm
    rw [norm_mul]
    calc ‖alphaCoeff (q : ℂ) a b n‖ * ‖f n‖
        ≤ (M * D ^ n) * (C * q ^ (-(n : ℤ)) * ‖Complex.exp w₀‖ ^ n) :=
          mul_le_mul (norm_alphaCoeff_le_of_sum_bound hD.le hsum n) (hf n) (norm_nonneg _)
            (by positivity)
      _ = M * C * (D * ‖Complex.exp w₀‖ / q) ^ n := by
          rw [div_pow, mul_pow, zpow_neg, zpow_natCast]; ring
  have hs1 := hs_of C_rot _hCrot vRot hvRot_bd
  have hs2 := hs_of C_v _hCv v hv_bd
  rw [← mul_sub, ← hs1.tsum_sub hs2]
  have hterm : (∑' n : ℕ, (alphaCoeff (q : ℂ) a b n * vRot n - alphaCoeff (q : ℂ) a b n * v n)) =
      (∑' n : ℕ,
          alphaCoeff (q : ℂ) a b n * (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2)) *
        (-2 * Real.pi * Complex.I * κ (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2)) := by
    rw [← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    rw [← mul_sub, hsub n]
    have hneg1 : (-1 : ℂ) ^ ((n : ℤ) - 1) = -((-1 : ℂ) ^ n) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one, zpow_natCast]; ring
    rw [hneg1]; ring
  rw [hterm, ← stokesMult_def]; ring

/-- Solution monodromy formula `\eqref{connection}` for `ySolE`: crossing the negative real axis
from $\mathrm{Im}(w_0) \in (-\pi, 0)$ to $w_0 + 2\pi i$ picks up the second solution:
$$y_E^{(\alpha)}(w_0 + 2\pi i) - y_E(e^{w_0})
  = -2\pi i\, K(q)\, \kappa_E(e^{w_0 + \pi i} q^2)\, u(e^{w_0}).$$ -/
theorem ySolRotE_sub_ySolE {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M) (hD : 0 < D)
    (hα : α < Real.pi) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w₀ : ℂ} (hw_lo : -Real.pi < w₀.im) (hw_hi : w₀.im < 0)
    (hα_lo : Real.pi + w₀.im < α) (hw_rad : ‖Complex.exp w₀‖ < q / D) :
    ySolRotE q a b α (w₀ + 2 * Real.pi * Complex.I) - ySolE q a b (Complex.exp w₀) =
      -2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b *
        kappaE q (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2) *
        uSol (q : ℂ) a b (Complex.exp w₀) := by
  have hα0 : 0 < α := by linarith
  have hzw_slit : Complex.exp w₀ ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane le_rfl
      (exp_mem_openSector_of_im_lt_m (abs_lt.mpr ⟨hw_lo, by linarith [Real.pi_pos]⟩))
  have hexp_per : Complex.exp (w₀ + 2 * Real.pi * Complex.I) = Complex.exp w₀ := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  set δ : ℝ := min (α - (Real.pi + w₀.im)) (Real.pi + α - (w₀.im + 2 * Real.pi)) / 2
  have hδ0 : 0 < δ := half_pos (lt_min (by linarith) (by linarith))
  have hδ_le1 : 2 * δ ≤ α - (Real.pi + w₀.im) := by
    have hmin := min_le_left (α - (Real.pi + w₀.im)) (Real.pi + α - (w₀.im + 2 * Real.pi))
    dsimp [δ]; linarith
  have hδ_le2 : 2 * δ ≤ Real.pi + α - (w₀.im + 2 * Real.pi) := by
    have hmin := min_le_right (α - (Real.pi + w₀.im)) (Real.pi + α - (w₀.im + 2 * Real.pi))
    dsimp [δ]; linarith
  have hδ : δ < Real.pi := by linarith [Real.pi_pos]
  have hw2_lo : α - Real.pi + δ < (w₀ + 2 * Real.pi * Complex.I).im := by
    simp [Complex.add_im, Complex.mul_im]; linarith
  have hw2_hi : (w₀ + 2 * Real.pi * Complex.I).im < Real.pi + α - δ := by
    simp [Complex.add_im, Complex.mul_im]; linarith
  have hv_bd : ∃ C_v ≥ 0, ∀ n : ℕ, ‖vHyperE q n (Complex.exp w₀)‖ ≤
      C_v * q ^ (-(n : ℤ)) * ‖Complex.exp w₀‖ ^ n := by
    rcases le_or_gt 0 (Complex.exp w₀).re with hre | _
    · exact ⟨1, zero_le_one, fun n ↦ by
        simpa using norm_vHyperE_le_of_re_nonneg hq0 hq1 n hre (Complex.exp_ne_zero _)⟩
    · have harg_lt : |(Complex.exp w₀).arg| < Real.pi := by
        rw [Complex.mem_slitPlane_iff_arg] at hzw_slit
        exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) hzw_slit.1⟩
      have harg_gt : Real.pi / 2 < |(Complex.exp w₀).arg| := by
        by_contra hle; push Not at hle
        have hcos : 0 ≤ Real.cos (Complex.exp w₀).arg :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
        have hre : 0 ≤ (Complex.exp w₀).re := by
          rw [← Complex.norm_mul_cos_arg]; exact mul_nonneg (norm_nonneg _) hcos
        linarith
      exact ⟨_, (Real.exp_pos _).le, fun n ↦ norm_vHyperE_le_of_sector hq0 hq1 n harg_gt harg_lt⟩
  obtain ⟨C_v, hCv, hv_bd'⟩ := hv_bd
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith)
  rw [ySolRotE_def, hexp_per, ySolE_eq_uSol_mul_tsum_vHyperE hq0 hq1 hM hD hsum hzw_slit hw_rad]
  refine ySol_monodromy_of_v_sub hq0 hq1 hM hD
    (C_rot := Real.exp (-(α ^ 2) / (2 * Real.log q)) / Real.sin (δ / 2))
    (div_nonneg (Real.exp_pos _).le hsin_pos.le) hCv hsum hw_rad (fun n ↦ ?_) hv_bd'
    (fun n ↦ vHyperRotE_sub_vHyperE hq0 hq1 hα n hw_lo hw_hi hα_lo)
  simpa [hexp_per] using norm_vHyperRotE_le hq0 hq1 hα0 hα hδ0 hδ n hw2_lo hw2_hi

/-- Connection formula `\eqref{connectionsimple}` for `ySolE`:
$y_E(e^{w_0}) - y_E^{(\alpha)}(w_0 + 2\pi i)
  = 2\pi i\, K(q)\, \kappa_E(e^{w_0 + \pi i} q^2)\, u(e^{w_0})$. -/
theorem ySolE_sub_ySolRotE {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M) (hD : 0 < D)
    (hα : α < Real.pi) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w₀ : ℂ} (hw_lo : -Real.pi < w₀.im) (hw_hi : w₀.im < 0)
    (hα_lo : Real.pi + w₀.im < α) (hw_rad : ‖Complex.exp w₀‖ < q / D) :
    ySolE q a b (Complex.exp w₀) - ySolRotE q a b α (w₀ + 2 * Real.pi * Complex.I) =
      2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b *
        kappaE q (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2) *
        uSol (q : ℂ) a b (Complex.exp w₀) := by
  have h := congrArg Neg.neg
    (ySolRotE_sub_ySolE hq0 hq1 hM hD hα hsum hw_lo hw_hi hα_lo hw_rad)
  rw [neg_sub] at h; rw [h]; ring

/-- Solution monodromy formula `\eqref{connection}` for `ySolTheta`:
$$y_\theta^{(\alpha)}(w_0 + 2\pi i) - y_\theta(e^{w_0})
  = -2\pi i\, K(q)\, \kappa_\theta(e^{w_0 + \pi i} q^2)\, u(e^{w_0}).$$ -/
theorem ySolRotTheta_sub_ySolTheta {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (hα : α < Real.pi) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w₀ : ℂ} (hw_lo : -Real.pi < w₀.im) (hw_hi : w₀.im < 0)
    (hα_lo : Real.pi + w₀.im < α) (hw_rad : ‖Complex.exp w₀‖ < q / D) :
    ySolRotTheta q a b α (w₀ + 2 * Real.pi * Complex.I) - ySolTheta q a b (Complex.exp w₀) =
      -2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b *
        kappaTheta q (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2) *
        uSol (q : ℂ) a b (Complex.exp w₀) := by
  have hα0 : 0 < α := by linarith
  have hzw_slit : Complex.exp w₀ ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane le_rfl
      (exp_mem_openSector_of_im_lt_m (abs_lt.mpr ⟨hw_lo, by linarith [Real.pi_pos]⟩))
  have hexp_per : Complex.exp (w₀ + 2 * Real.pi * Complex.I) = Complex.exp w₀ := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  set δ : ℝ := min (α - (Real.pi + w₀.im)) (Real.pi + α - (w₀.im + 2 * Real.pi)) / 2
  have hδ0 : 0 < δ := half_pos (lt_min (by linarith) (by linarith))
  have hδ_le1 : 2 * δ ≤ α - (Real.pi + w₀.im) := by
    have hmin := min_le_left (α - (Real.pi + w₀.im)) (Real.pi + α - (w₀.im + 2 * Real.pi))
    dsimp [δ]; linarith
  have hδ_le2 : 2 * δ ≤ Real.pi + α - (w₀.im + 2 * Real.pi) := by
    have hmin := min_le_right (α - (Real.pi + w₀.im)) (Real.pi + α - (w₀.im + 2 * Real.pi))
    dsimp [δ]; linarith
  have hδ : δ < Real.pi := by linarith [Real.pi_pos]
  have hw2_lo : α - Real.pi + δ < (w₀ + 2 * Real.pi * Complex.I).im := by
    simp [Complex.add_im, Complex.mul_im]; linarith
  have hw2_hi : (w₀ + 2 * Real.pi * Complex.I).im < Real.pi + α - δ := by
    simp [Complex.add_im, Complex.mul_im]; linarith
  obtain ⟨C_rot, hCrot_pos, hCrot⟩ := norm_vHyperRotTheta_le hq0 hq1 hα0 hα hδ0 hδ
  obtain ⟨C_v, hCv_pos, hv_bd⟩ := vHyperTheta_bound_slitPlane hq0 hq1 hzw_slit
  rw [ySolRotTheta_def, hexp_per,
    ySolTheta_eq_uSol_mul_tsum_vHyperTheta hq0 hq1 hM hD hsum hzw_slit hw_rad]
  refine ySol_monodromy_of_v_sub hq0 hq1 hM hD hCrot_pos.le hCv_pos.le hsum hw_rad (fun n ↦ ?_)
    hv_bd (fun n ↦ vHyperRotTheta_sub_vHyperTheta hq0 hq1 hα n hw_lo hw_hi hα_lo)
  simpa [hexp_per] using hCrot n hw2_lo hw2_hi

/-- Connection formula `\eqref{connectionsimple}` for `ySolTheta`:
$y_\theta(e^{w_0}) - y_\theta^{(\alpha)}(w_0 + 2\pi i)
  = 2\pi i\, K(q)\, \kappa_\theta(e^{w_0 + \pi i} q^2)\, u(e^{w_0})$. -/
theorem ySolTheta_sub_ySolRotTheta {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (hα : α < Real.pi) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w₀ : ℂ} (hw_lo : -Real.pi < w₀.im) (hw_hi : w₀.im < 0)
    (hα_lo : Real.pi + w₀.im < α) (hw_rad : ‖Complex.exp w₀‖ < q / D) :
    ySolTheta q a b (Complex.exp w₀) - ySolRotTheta q a b α (w₀ + 2 * Real.pi * Complex.I) =
      2 * Real.pi * Complex.I * stokesMult (q : ℂ) a b *
        kappaTheta q (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2) *
        uSol (q : ℂ) a b (Complex.exp w₀) := by
  have h := congrArg Neg.neg
    (ySolRotTheta_sub_ySolTheta hq0 hq1 hM hD hα hsum hw_lo hw_hi hα_lo hw_rad)
  rw [neg_sub] at h; rw [h]; ring

end RotatedContinuations

/-! ### §6 Slit-Plane Holomorphicity and Uniform Boundedness of `ySolE` and `ySolTheta` -/

section SlitPlaneRegularity

private lemma norm_vHyperE_le_slitPlane_uniform {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖vHyperE q n z‖ ≤
      Real.exp (-((Real.pi / 2) ^ 2) / (2 * Real.log q)) * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hexp1 : (1 : ℝ) ≤ Real.exp (-((Real.pi / 2) ^ 2) / (2 * Real.log q)) := by
    rw [Real.one_le_exp_iff]
    exact div_nonneg_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num) hlogq.le)
  rcases le_or_gt 0 z.re with hre | hre
  · calc ‖vHyperE q n z‖ ≤ 1 * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
          simpa using norm_vHyperE_le_of_re_nonneg hq0 hq1 n hre hz0
      _ ≤ Real.exp (-((Real.pi / 2) ^ 2) / (2 * Real.log q)) * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
          gcongr
  · have harg_lt : |z.arg| < Real.pi := by
      rw [Complex.mem_slitPlane_iff_arg] at hz
      exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) hz.1⟩
    have harg_gt : Real.pi / 2 < |z.arg| := by
      by_contra hle; push Not at hle
      have hcos : 0 ≤ Real.cos z.arg :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
      have hre_nn : 0 ≤ z.re := by
        rw [← Complex.norm_mul_cos_arg z]; exact mul_nonneg (norm_nonneg _) hcos
      linarith
    have hsq_le : (|z.arg| - Real.pi / 2) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
      have h1 : 0 ≤ |z.arg| - Real.pi / 2 := by linarith
      have h2 : |z.arg| - Real.pi / 2 ≤ Real.pi / 2 := by linarith
      nlinarith
    have hexp_le : Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) ≤
        Real.exp (-((Real.pi / 2) ^ 2) / (2 * Real.log q)) := by
      rw [Real.exp_le_exp, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right (by linarith) (inv_nonpos.mpr (by linarith))
    calc ‖vHyperE q n z‖
        ≤ Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) *
            q ^ (-(n : ℤ)) * ‖z‖ ^ n := norm_vHyperE_le_of_sector hq0 hq1 n harg_gt harg_lt
      _ ≤ Real.exp (-((Real.pi / 2) ^ 2) / (2 * Real.log q)) * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
          gcongr

private lemma norm_vHyperTheta_le_slitPlane_uniform {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C_θ : ℝ, 1 ≤ C_θ ∧ ∀ (n : ℕ) {z : ℂ}, z ∈ Complex.slitPlane →
      ‖vHyperTheta q n z‖ ≤ C_θ * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  have hqh0 : 0 < qHat q := by rw [qHat_def]; exact Real.exp_pos _
  have hqh1 : qHat q < 1 := by
    rw [qHat_def, Real.exp_lt_one_iff]
    exact div_neg_of_pos_of_neg (mul_pos two_pos (sq_pos_of_pos Real.pi_pos))
      (Real.log_neg hq0 hq1)
  have hsq1 : Real.sqrt (qHat q) < 1 := Real.sqrt_lt' one_pos |>.mpr (by simpa using hqh1)
  have hqp_pos : 0 < TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) :=
    qPochhammerInf_self_pos (sq_nonneg _) (pow_lt_one₀ hqh0.le hqh1 two_ne_zero)
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  set C_0 : ℝ :=
    (Real.exp (-((Real.pi / 2) ^ 2) / (2 * Real.log q)) /
        TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) ^ 3) *
      ((1 + Real.sqrt (qHat q)) / (1 - Real.sqrt (qHat q)))
  refine ⟨max 1 C_0, le_max_left _ _, fun n z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  rcases le_or_gt 0 z.re with hre | hre
  · calc ‖vHyperTheta q n z‖ ≤ 1 * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
          simpa using norm_vHyperTheta_le_of_re_nonneg hq0 hq1 n hre hz0
      _ ≤ max 1 C_0 * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by gcongr; exact le_max_left _ _
  · have harg_lt : |z.arg| < Real.pi := by
      rw [Complex.mem_slitPlane_iff_arg] at hz
      exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) hz.1⟩
    have harg_gt : Real.pi / 2 < |z.arg| := by
      by_contra hle; push Not at hle
      have hcos : 0 ≤ Real.cos z.arg :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
      have hre_nn : 0 ≤ z.re := by
        rw [← Complex.norm_mul_cos_arg z]; exact mul_nonneg (norm_nonneg _) hcos
      linarith
    have hsq_le : (|z.arg| - Real.pi / 2) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
      have h1 : 0 ≤ |z.arg| - Real.pi / 2 := by linarith
      have h2 : |z.arg| - Real.pi / 2 ≤ Real.pi / 2 := by linarith
      nlinarith
    have hexp_le : Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) ≤
        Real.exp (-((Real.pi / 2) ^ 2) / (2 * Real.log q)) := by
      rw [Real.exp_le_exp, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right (by linarith) (inv_nonpos.mpr (by linarith))
    have hC_le : (Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) /
          TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) ^ 3) *
        ((1 + Real.sqrt (qHat q)) / (1 - Real.sqrt (qHat q))) ≤ max 1 C_0 :=
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hexp_le (pow_nonneg hqp_pos.le 3))
        (div_nonneg (by positivity) (sub_pos.mpr hsq1).le)).trans (le_max_right _ _)
    calc ‖vHyperTheta q n z‖
        ≤ ((Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) /
              TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) ^ 3) *
            ((1 + Real.sqrt (qHat q)) / (1 - Real.sqrt (qHat q)))) *
            q ^ (-(n : ℤ)) * ‖z‖ ^ n :=
          norm_vHyperTheta_le_of_sector hq0 hq1 n hz harg_gt
      _ ≤ max 1 C_0 * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by gcongr

private lemma differentiableOn_vHyper_slitPlane_of_kappa {q : ℝ} (hq0 : 0 < q)
    {κ : ℂ → ℂ} (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (hκ_bd : ∀ {θ : ℝ}, 0 < θ → θ < Real.pi → ∀ k : ℤ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ, ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (n : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * z)) /
          (1 + (t : ℂ))) Complex.slitPlane := by
  intro z₀ hz₀
  have h1_mem : ∀ z ∈ Complex.slitPlane,
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * z)) /
          (1 + (t : ℂ)) =
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * z ^ n *
        ∫ s in Set.Ioi (0 : ℝ),
          (s : ℂ) ^ ((n : ℤ) - 1) * κ (s : ℂ) / (1 + (s : ℂ) * (q : ℂ) * z) :=
    fun z hz ↦ zpow_mul_kappa_div_one_add_eq hq0 hκ_diff hκ_bd n hz
  have hz₀_arg : |z₀.arg| < Real.pi := by
    rw [Complex.mem_slitPlane_iff_arg] at hz₀
    exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg z₀, lt_of_le_of_ne (Complex.arg_le_pi z₀) hz₀.1⟩
  set θ₀ : ℝ := (|z₀.arg| + Real.pi) / 2
  set δ : ℝ := (Real.pi - |z₀.arg|) / 2
  have hθ₀_gt : |z₀.arg| < θ₀ := by dsimp [θ₀]; linarith
  have hδ0 : 0 < δ := half_pos (sub_pos.mpr hz₀_arg)
  have hδ : δ < Real.pi := by
    have : 0 ≤ |z₀.arg| := abs_nonneg _
    dsimp [δ]; linarith
  have hθ₀_eq : θ₀ = Real.pi - δ := by dsimp [θ₀, δ]; ring
  have hz₀_sec : z₀ ∈ Complex.openSector (Real.pi - δ) := by
    rw [← hθ₀_eq, Complex.mem_openSector_iff]
    exact ⟨Complex.slitPlane_ne_zero hz₀, hθ₀_gt⟩
  obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhds_iff.mp
    ((Complex.isOpen_openSector (Real.pi - δ)).mem_nhds hz₀_sec)
  have hr_slit : Metric.ball z₀ r ⊆ Complex.slitPlane :=
    hr_sub.trans (Complex.openSector_subset_slitPlane (by linarith))
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith)
  let F : ℂ → ℝ → ℂ := fun z s ↦
    (s : ℂ) ^ ((n : ℤ) - 1) * κ (s : ℂ) / (1 + (s : ℂ) * (q : ℂ) * z)
  let F' : ℂ → ℝ → ℂ := fun z s ↦
    -((s : ℂ) ^ (n : ℤ) * κ (s : ℂ) * (q : ℂ)) / (1 + (s : ℂ) * (q : ℂ) * z) ^ 2
  let bound : ℝ → ℝ := fun s ↦
    (q / Real.sin (δ / 2) ^ 2) * ‖(s : ℂ) ^ (n : ℤ) * κ (s : ℂ)‖
  have hden_ge : ∀ z ∈ Metric.ball z₀ r, ∀ s : ℝ, 0 < s →
      Real.sin (δ / 2) ≤ ‖1 + (s : ℂ) * (q : ℂ) * z‖ := fun z hz s hs ↦ by
    have hmem : (s : ℂ) * (q : ℂ) * z ∈ Complex.openSector (Real.pi - δ) := by
      rw [mul_assoc, Complex.ofReal_mul_mem_openSector_iff hs,
        Complex.ofReal_mul_mem_openSector_iff hq0]
      exact hr_sub hz
    exact one_add_mul_lower_bound_of_mem_openSector hδ0 hδ hmem
  have hmeas : ∀ z ∈ Metric.ball z₀ r,
      AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) := fun z hz ↦ by
    refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioi
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    have hs_slit : (s : ℂ) ∈ Complex.slitPlane := Or.inl hs_pos
    have hden_ne : 1 + (s : ℂ) * (q : ℂ) * z ≠ 0 := by
      have hlow := hden_ge z hz s hs_pos
      intro h0; rw [h0, norm_zero] at hlow; linarith
    have hd_id : DifferentiableAt ℂ (fun x : ℂ ↦ x) (s : ℂ) := differentiableAt_fun_id
    have hd_num := (hd_id.zpow (m := (n : ℤ) - 1)
      (Or.inl (Complex.ofReal_ne_zero.mpr hs_pos.ne'))).mul
      (hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hs_slit))
    have hd_den := ((hd_id.mul_const (q : ℂ)).mul_const z).const_add 1
    exact (hd_num.div hd_den hden_ne).continuousAt.comp_continuousWithinAt
      Complex.continuous_ofReal.continuousWithinAt
  have hF_int : Integrable (F z₀) (volume.restrict (Set.Ioi 0)) := by
    have hbase := integrableOn_Ioi_zpow_kappa (k := (n : ℤ) - 1) hκ_diff
      (hκ_bd (by positivity : (0 : ℝ) < Real.pi / 2) (by linarith [Real.pi_pos]) ((n : ℤ) - 1))
    refine (hbase.norm.const_mul (Real.sin (δ / 2))⁻¹).mono'
      (hmeas z₀ (Metric.mem_ball_self hr0)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hlow := hden_ge z₀ (Metric.mem_ball_self hr0) s (Set.mem_Ioi.mp hs)
    dsimp [F]; rw [norm_div, div_eq_mul_inv, mul_comm _ ‖1 + _‖⁻¹]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hsin_pos hlow) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioi
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    have hs_slit : (s : ℂ) ∈ Complex.slitPlane := Or.inl hs_pos
    have hden_ne : 1 + (s : ℂ) * (q : ℂ) * z₀ ≠ 0 := by
      have hlow := hden_ge z₀ (Metric.mem_ball_self hr0) s hs_pos
      intro h0; rw [h0, norm_zero] at hlow; linarith
    have hd_id : DifferentiableAt ℂ (fun x : ℂ ↦ x) (s : ℂ) := differentiableAt_fun_id
    have hd_num := ((hd_id.zpow (m := (n : ℤ))
      (Or.inl (Complex.ofReal_ne_zero.mpr hs_pos.ne'))).mul
      (hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hs_slit))).mul_const
      (q : ℂ) |>.neg
    have hd_den := (((hd_id.mul_const (q : ℂ)).mul_const z₀).const_add 1).pow 2
    exact (hd_num.div hd_den (pow_ne_zero 2 hden_ne)).continuousAt.comp_continuousWithinAt
      Complex.continuous_ofReal.continuousWithinAt
  have bound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_Ioi_zpow_kappa (k := (n : ℤ)) hκ_diff
      (hκ_bd (by positivity : (0 : ℝ) < Real.pi / 2) (by linarith [Real.pi_pos])
        (n : ℤ))).norm.const_mul _
  have h_bound : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ z ∈ Metric.ball z₀ r,
      ‖F' z s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
    have hlow := hden_ge z hz s (Set.mem_Ioi.mp hs)
    have hden_sq : Real.sin (δ / 2) ^ 2 ≤ ‖1 + (s : ℂ) * (q : ℂ) * z‖ ^ 2 := by gcongr
    dsimp [F', bound]
    rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le, norm_pow]
    exact (div_le_div₀ (by positivity) le_rfl (sq_pos_of_pos hsin_pos) hden_sq).trans_eq (by ring)
  have h_diff : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ z ∈ Metric.ball z₀ r,
      HasDerivAt (F · s) (F' z s) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hden_ne : 1 + (s : ℂ) * (q : ℂ) * z ≠ 0 := by
      have hlow := hden_ge z hz s hs_pos
      intro h0; rw [h0, norm_zero] at hlow; linarith
    have hd_den : HasDerivAt (fun x : ℂ ↦ 1 + (s : ℂ) * (q : ℂ) * x) ((s : ℂ) * (q : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul ((s : ℂ) * (q : ℂ))).const_add 1
    have hd_div := (hasDerivAt_const z ((s : ℂ) ^ ((n : ℤ) - 1) * κ (s : ℂ))).div hd_den hden_ne
    refine hd_div.congr_deriv ?_
    have hpow : (s : ℂ) ^ ((n : ℤ) - 1) * (s : ℂ) = (s : ℂ) ^ (n : ℤ) := by
      rw [← zpow_add_one₀ hs0]; congr 1; ring
    dsimp [F']; rw [← hpow]; ring
  have hint_deriv :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr0)
      (Eventually.mono (Metric.ball_mem_nhds z₀ hr0) hmeas) hF_int hF'_meas h_bound bound_int
      h_diff).2
  have hd_prod : DifferentiableAt ℂ (fun z : ℂ ↦
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * z ^ n * ∫ s in Set.Ioi (0 : ℝ), F z s) z₀ :=
    ((differentiableAt_fun_id.pow n).const_mul _).mul hint_deriv.differentiableAt
  refine (hd_prod.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds z₀ hr0] with z hz
  exact h1_mem z (hr_slit hz)

private lemma differentiableOn_ySol_slitPlane_of_v {q M D C_v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) (hCv : 0 ≤ C_v) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (v : ℕ → ℂ → ℂ)
    (hv_diff : ∀ n : ℕ, DifferentiableOn ℂ (v n) Complex.slitPlane)
    (hv_bd : ∀ (n : ℕ) {z : ℂ}, z ∈ Complex.slitPlane →
      ‖v n z‖ ≤ C_v * q ^ (-(n : ℤ)) * ‖z‖ ^ n) :
    DifferentiableOn ℂ (fun z : ℂ ↦
        uSol (q : ℂ) a b z * ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * v n z)
      (Complex.slitPlane ∩ Metric.ball 0 (q / D)) := by
  intro z₀ hz₀
  have hz₀_rad : ‖z₀‖ < q / D := by simpa [Metric.mem_ball, dist_zero_right] using hz₀.2
  let R₁ : ℝ := (‖z₀‖ + q / D) / 2
  have hR₁_lo : ‖z₀‖ < R₁ := by dsimp [R₁]; linarith
  have hR₁_hi : R₁ < q / D := by dsimp [R₁]; linarith
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp
    ((Complex.isOpen_slitPlane.inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
      ⟨hz₀.1, hR₁_lo⟩)
  set U : Set ℂ := Metric.ball z₀ r
  have hu_diff : DifferentiableOn ℂ (uSol (q : ℂ) a b) U :=
    (differentiableOn_uSol_of_sum_bound hD hsum).mono fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact ((hr hz).2.trans hR₁_hi).trans_le (by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hD.le) hq1.le)
  have hDRq : D * R₁ / q < 1 := (div_lt_one hq0).mpr (by
    calc D * R₁ < D * (q / D) := mul_lt_mul_of_pos_left hR₁_hi hD
      _ = q := mul_div_cancel₀ q hD.ne')
  have h_sum_u : Summable fun n : ℕ ↦ M * C_v * (D * R₁ / q) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hDRq).mul_left (M * C_v)
  have htsum_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * v n z) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm h_sum_u (fun n ↦ ?_) Metric.isOpen_ball
      fun n z hz ↦ ?_
    · exact ((hv_diff n).mono fun w hw ↦ (hr hw).1).const_mul _
    · have hα_bd := norm_alphaCoeff_le_of_sum_bound hD.le hsum n
      have hvz := hv_bd n (hr hz).1
      have hz_pow : ‖z‖ ^ n ≤ R₁ ^ n := pow_le_pow_left₀ (norm_nonneg _) (hr hz).2.le n
      have hpow_eq : (D * R₁ / q) ^ n = D ^ n * R₁ ^ n * (q ^ n)⁻¹ := by
        rw [div_pow, mul_pow, div_eq_mul_inv]
      rw [norm_mul]
      calc ‖alphaCoeff (q : ℂ) a b n‖ * ‖v n z‖
          ≤ (M * D ^ n) * (C_v * q ^ (-(n : ℤ)) * R₁ ^ n) :=
            mul_le_mul hα_bd (hvz.trans (mul_le_mul_of_nonneg_left hz_pow (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = M * C_v * (D ^ n * R₁ ^ n * (q ^ n)⁻¹) := by rw [zpow_neg, zpow_natCast]; ring
        _ = M * C_v * (D * R₁ / q) ^ n := by rw [hpow_eq]
  exact ((hu_diff.mul htsum_diff).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))).differentiableWithinAt

/-- Complex differentiability of `ySolE q a b` on `(Complex.slitPlane ∩ Metric.ball 0 (q / D))`. -/
theorem differentiableOn_ySolE_slitPlane {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    DifferentiableOn ℂ (ySolE q a b) (Complex.slitPlane ∩ Metric.ball 0 (q / D)) := by
  have hv_diff : ∀ n : ℕ, DifferentiableOn ℂ (vHyperE q n) Complex.slitPlane := fun n ↦ by
    have heq : vHyperE q n = fun z : ℂ ↦
        (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
          ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℤ) - 1) * kappaE q ((t : ℂ) / ((q : ℂ) * z)) /
            (1 + (t : ℂ)) := funext (vHyperE_def q n)
    rw [heq]
    exact differentiableOn_vHyper_slitPlane_of_kappa hq0 (differentiableOn_kappaE_slitPlane hq0 hq1)
      (fun hθ0 hθ k ↦ kappaE_superpoly_bound hq0 hq1 hθ0.le hθ k) n
  have hmain := differentiableOn_ySol_slitPlane_of_v hq0 hq1 hM hD (Real.exp_pos _).le hsum
    (vHyperE q) hv_diff (fun n z hz ↦ norm_vHyperE_le_slitPlane_uniform hq0 hq1 n hz)
  refine hmain.congr fun z hz ↦ ?_
  rw [ySolE_eq_uSol_mul_tsum_vHyperE hq0 hq1 hM hD hsum hz.1
    (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)]

/-- Complex differentiability of `ySolTheta q a b` on
`(Complex.slitPlane ∩ Metric.ball 0 (q / D))`. -/
theorem differentiableOn_ySolTheta_slitPlane {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    DifferentiableOn ℂ (ySolTheta q a b) (Complex.slitPlane ∩ Metric.ball 0 (q / D)) := by
  have hv_diff : ∀ n : ℕ, DifferentiableOn ℂ (vHyperTheta q n) Complex.slitPlane := fun n ↦ by
    have heq : vHyperTheta q n = fun z : ℂ ↦
        (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            (t : ℂ) ^ ((n : ℤ) - 1) * kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) /
              (1 + (t : ℂ)) := funext (vHyperTheta_def q n)
    rw [heq]
    exact differentiableOn_vHyper_slitPlane_of_kappa hq0
      (differentiableOn_kappaTheta_slitPlane hq0 hq1)
      (fun hθ0 hθ k ↦ kappaTheta_superpoly_bound hq0 hq1 hθ0 hθ k) n
  obtain ⟨C_θ, hCθ, hv_bd⟩ := norm_vHyperTheta_le_slitPlane_uniform hq0 hq1
  have hmain := differentiableOn_ySol_slitPlane_of_v hq0 hq1 hM hD (by positivity) hsum
    (vHyperTheta q) hv_diff (fun n z hz ↦ hv_bd n hz)
  refine hmain.congr fun z hz ↦ ?_
  rw [ySolTheta_eq_uSol_mul_tsum_vHyperTheta hq0 hq1 hM hD hsum hz.1
    (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)]

private lemma norm_ySol_le_of_slitPlane_v_bound {q M D C_v R : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) (hCv : 0 ≤ C_v) (_hR0 : 0 < R) (hR : R < q / D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (v : ℕ → ℂ → ℂ)
    (hv_bd : ∀ (n : ℕ) {z : ℂ}, z ∈ Complex.slitPlane →
      ‖v n z‖ ≤ C_v * q ^ (-(n : ℤ)) * ‖z‖ ^ n) :
    ∃ C_y : ℝ, 0 ≤ C_y ∧ ∀ {z : ℂ}, z ∈ Complex.slitPlane → ‖z‖ ≤ R →
      ‖uSol (q : ℂ) a b z * ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * v n z‖ ≤ C_y := by
  have hDR_lt : D * R < 1 := by
    calc D * R < D * (q / D) := mul_lt_mul_of_pos_left hR hD
      _ = q := mul_div_cancel₀ q hD.ne'
      _ < 1 := hq1
  have hDRq_lt : D * R / q < 1 := (div_lt_one hq0).mpr (by
    calc D * R < D * (q / D) := mul_lt_mul_of_pos_left hR hD
      _ = q := mul_div_cancel₀ q hD.ne')
  refine ⟨(M / (1 - D * R)) * (M * C_v / (1 - D * R / q)), by positivity, fun {z} hz hzR ↦ ?_⟩
  have hsu : Summable fun m : ℕ ↦ ‖dCoeff (q : ℂ) a b m * z ^ m‖ := by
    refine ((summable_geometric_of_lt_one (by positivity) hDR_lt).mul_left M).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [norm_mul, norm_pow, mul_pow]
    have h1 := mul_le_mul (norm_dCoeff_le_of_sum_bound hD.le hsum m)
      (pow_le_pow_left₀ (norm_nonneg _) hzR m) (pow_nonneg (norm_nonneg _) m) (by positivity)
    linarith [h1]
  have hu_le : ‖uSol (q : ℂ) a b z‖ ≤ M / (1 - D * R) := by
    have hgeom : Summable fun m : ℕ ↦ M * (D * R) ^ m :=
      (summable_geometric_of_lt_one (by positivity) hDR_lt).mul_left M
    rw [uSol_def]
    refine (norm_tsum_le_tsum_norm hsu).trans ((hsu.tsum_le_tsum (fun m ↦ ?_) hgeom).trans_eq ?_)
    · rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
      exact mul_le_mul (norm_dCoeff_le_of_sum_bound hD.le hsum m)
        (pow_le_pow_left₀ (norm_nonneg _) hzR m) (pow_nonneg (norm_nonneg _) m) (by positivity)
    · rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hDR_lt]; ring
  have hsv : Summable fun n : ℕ ↦ ‖alphaCoeff (q : ℂ) a b n * v n z‖ := by
    refine ((summable_geometric_of_lt_one (by positivity) hDRq_lt).mul_left
      (M * C_v)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul]
    calc ‖alphaCoeff (q : ℂ) a b n‖ * ‖v n z‖
        ≤ (M * D ^ n) * (C_v * q ^ (-(n : ℤ)) * R ^ n) :=
          mul_le_mul (norm_alphaCoeff_le_of_sum_bound hD.le hsum n)
            ((hv_bd n hz).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hzR n) (by positivity))) (norm_nonneg _)
            (by positivity)
      _ = M * C_v * (D * R / q) ^ n := by rw [div_pow, mul_pow, zpow_neg, zpow_natCast]; ring
  have hv_le : ‖∑' n : ℕ, alphaCoeff (q : ℂ) a b n * v n z‖ ≤ M * C_v / (1 - D * R / q) := by
    have hgeom : Summable fun n : ℕ ↦ M * C_v * (D * R / q) ^ n :=
      (summable_geometric_of_lt_one (by positivity) hDRq_lt).mul_left (M * C_v)
    refine (norm_tsum_le_tsum_norm hsv).trans ((hsv.tsum_le_tsum (fun n ↦ ?_) hgeom).trans_eq ?_)
    · rw [norm_mul]
      calc ‖alphaCoeff (q : ℂ) a b n‖ * ‖v n z‖
          ≤ (M * D ^ n) * (C_v * q ^ (-(n : ℤ)) * R ^ n) :=
            mul_le_mul (norm_alphaCoeff_le_of_sum_bound hD.le hsum n)
              ((hv_bd n hz).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hzR n) (by positivity))) (norm_nonneg _)
              (by positivity)
        _ = M * C_v * (D * R / q) ^ n := by rw [div_pow, mul_pow, zpow_neg, zpow_natCast]; ring
    · rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hDRq_lt]; ring
  rw [norm_mul]
  exact mul_le_mul hu_le hv_le (norm_nonneg _) (by positivity)

/-- Uniform boundedness of `ySolE q a b` on `{z ∈ Complex.slitPlane | ‖z‖ ≤ R}` for
$0 < R < q / D$. -/
theorem norm_ySolE_le_of_slitPlane {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (hR0 : 0 < R) (hR : R < q / D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    ∃ C_y : ℝ, 0 ≤ C_y ∧ ∀ {z : ℂ}, z ∈ Complex.slitPlane → ‖z‖ ≤ R →
      ‖ySolE q a b z‖ ≤ C_y := by
  obtain ⟨C_y, hCy, hbd⟩ := norm_ySol_le_of_slitPlane_v_bound hq0 hq1 hM hD (Real.exp_pos _).le
    hR0 hR hsum (vHyperE q) (fun n z hz ↦ norm_vHyperE_le_slitPlane_uniform hq0 hq1 n hz)
  refine ⟨C_y, hCy, fun {z} hz hzR ↦ ?_⟩
  rw [ySolE_eq_uSol_mul_tsum_vHyperE hq0 hq1 hM hD hsum hz (hzR.trans_lt hR)]
  exact hbd hz hzR

/-- Uniform boundedness of `ySolTheta q a b` on `{z ∈ Complex.slitPlane | ‖z‖ ≤ R}` for
$0 < R < q / D$. -/
theorem norm_ySolTheta_le_of_slitPlane {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (hR0 : 0 < R) (hR : R < q / D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    ∃ C_y : ℝ, 0 ≤ C_y ∧ ∀ {z : ℂ}, z ∈ Complex.slitPlane → ‖z‖ ≤ R →
      ‖ySolTheta q a b z‖ ≤ C_y := by
  obtain ⟨C_θ, hCθ, hv_bd⟩ := norm_vHyperTheta_le_slitPlane_uniform hq0 hq1
  obtain ⟨C_y, hCy, hbd⟩ := norm_ySol_le_of_slitPlane_v_bound hq0 hq1 hM hD (by positivity)
    hR0 hR hsum (vHyperTheta q) (fun n z hz ↦ hv_bd n hz)
  refine ⟨C_y, hCy, fun {z} hz hzR ↦ ?_⟩
  rw [ySolTheta_eq_uSol_mul_tsum_vHyperTheta hq0 hq1 hM hD hsum hz (hzR.trans_lt hR)]
  exact hbd hz hzR

end SlitPlaneRegularity

end Papers.arxiv_2611_12688
