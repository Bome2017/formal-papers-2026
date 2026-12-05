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

import PaperLib.Analysis.Asymptotics.SectorCauchy
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2611_12688.CoeffBounds
import Papers.arxiv_2611_12688.ExactSolutions
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.HyperterminantsAndStokes
import Papers.arxiv_2611_12688.ThetaIdentities

/-!
# Analytic Continuation and Stokes Connection Formulas (`\eqref{573}`, `\eqref{connection}`)

This module formalizes §6 and §1.3 analytic continuation and Stokes monodromy formulas
for $y_E$ and $y_\theta$ across the negative real axis (`arXiv:2611.12688v1`).
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

private lemma q_ne_zero_sc {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

/-! ### §6 & §1.3 Analytic Continuation and Stokes Connection Formulas (`\eqref{573}`,
  `\eqref{connection}`, `\eqref{connectionsimple}`) -/

section StokesConnection

/-- Rotated-ray analytic continuation $v_{n,E}^{(\alpha)}(w)$ of $v_{n,E}(e^w)$ along the ray
$\tau = s e^{-i\alpha}$ ($|\alpha| < \pi$), holomorphic on the strip
$\{\alpha - \pi < \mathrm{Im}(w) < \pi + \alpha\}$ crossing the branch cut
$\mathrm{Im}(w) = \pm\pi$. -/
noncomputable def vHyperRotE (q : ℝ) (n : ℕ) (α : ℝ) (w : ℂ) : ℂ :=
  (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * Complex.exp ((n : ℂ) * w) *
    ∫ s in Set.Ioi (0 : ℝ),
      ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
        kappaE q ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) /
        (1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
        Complex.exp (-Complex.I * (α : ℂ))

/-- Defining formula for `vHyperRotE`. -/
theorem vHyperRotE_def (q : ℝ) (n : ℕ) (α : ℝ) (w : ℂ) :
    vHyperRotE q n α w =
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * Complex.exp ((n : ℂ) * w) *
        ∫ s in Set.Ioi (0 : ℝ),
          ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
            kappaE q ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) /
            (1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
            Complex.exp (-Complex.I * (α : ℂ)) := by unfold vHyperRotE; rfl

/-- Rotated-ray analytic continuation $v_{n,\theta}^{(\alpha)}(w)$ of $v_{n,\theta}(e^w)$ along
the ray $\tau = s e^{-i\alpha}$ ($|\alpha| < \pi$), holomorphic on
$\{\alpha - \pi < \mathrm{Im}(w) < \pi + \alpha\}$. -/
noncomputable def vHyperRotTheta (q : ℝ) (n : ℕ) (α : ℝ) (w : ℂ) : ℂ :=
  (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * Complex.exp ((n : ℂ) * w) *
    ∫ s in Set.Ioi (0 : ℝ),
      ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
        kappaTheta q ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) /
        (1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
        Complex.exp (-Complex.I * (α : ℂ))

/-- Defining formula for `vHyperRotTheta`. -/
theorem vHyperRotTheta_def (q : ℝ) (n : ℕ) (α : ℝ) (w : ℂ) :
    vHyperRotTheta q n α w =
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * Complex.exp ((n : ℂ) * w) *
        ∫ s in Set.Ioi (0 : ℝ),
          ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
            kappaTheta q ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) /
            (1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
            Complex.exp (-Complex.I * (α : ℂ)) := by unfold vHyperRotTheta; rfl

/-- Rotated-ray analytic continuation $y_E^{(\alpha)}(w)$ of $y_E(e^w)$ across the branch cut
$\mathrm{Im}(w) = \pm\pi$. -/
noncomputable def ySolRotE (q : ℝ) (a b : ℕ → ℂ) (α : ℝ) (w : ℂ) : ℂ :=
  uSol (q : ℂ) a b (Complex.exp w) *
    ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * vHyperRotE q n α w

/-- Defining formula for `ySolRotE`. -/
theorem ySolRotE_def (q : ℝ) (a b : ℕ → ℂ) (α : ℝ) (w : ℂ) :
    ySolRotE q a b α w =
      uSol (q : ℂ) a b (Complex.exp w) *
        ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * vHyperRotE q n α w := by unfold ySolRotE; rfl

/-- Rotated-ray analytic continuation $y_\theta^{(\alpha)}(w)$ of $y_\theta(e^w)$ across the
branch cut $\mathrm{Im}(w) = \pm\pi$. -/
noncomputable def ySolRotTheta (q : ℝ) (a b : ℕ → ℂ) (α : ℝ) (w : ℂ) : ℂ :=
  uSol (q : ℂ) a b (Complex.exp w) *
    ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * vHyperRotTheta q n α w

/-- Defining formula for `ySolRotTheta`. -/
theorem ySolRotTheta_def (q : ℝ) (a b : ℕ → ℂ) (α : ℝ) (w : ℂ) :
    ySolRotTheta q a b α w =
      uSol (q : ℂ) a b (Complex.exp w) *
        ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * vHyperRotTheta q n α w := by
  unfold ySolRotTheta; rfl

private lemma exp_mem_openSector_of_im_lt {θ : ℝ} {ζ : ℂ} (hζ : |ζ.im| < θ) :
    Complex.exp ζ ∈ Complex.openSector θ := by
  have hsplit : Complex.exp ζ =
      ((Real.exp ζ.re : ℝ) : ℂ) * Complex.exp ((ζ.im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im ζ]
    rw [Complex.exp_add, Complex.ofReal_exp]
  rw [hsplit]
  exact (Complex.ofReal_mul_mem_openSector_iff (Real.exp_pos ζ.re)).mpr
    (Complex.exp_mul_I_mem_openSector hζ)

private lemma ray_mem_openSector {α : ℝ} (hα : |α| < Real.pi) {s : ℝ} (hs : 0 < s) :
    (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) ∈
      Complex.openSector ((|α| + Real.pi) / 2) := by
  rw [Complex.ofReal_mul_mem_openSector_iff hs, show -Complex.I * (α : ℂ) =
    ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_mul_I_mem_openSector (by rw [abs_neg]; linarith)

private lemma ray_mem_slitPlane {α : ℝ} (hα : |α| < Real.pi) {s : ℝ} (hs : 0 < s) :
    (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) ∈ Complex.slitPlane :=
  Complex.openSector_subset_slitPlane (by linarith) (ray_mem_openSector hα hs)

private lemma one_add_ray_mul_q_exp_lower {q α δ : ℝ} (hq0 : 0 < q) (hδ0 : 0 < δ)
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

private lemma integrableOn_ray_zpow_kappa {κ : ℂ → ℂ} {α : ℝ} (hα : |α| < Real.pi)
    (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (hκ_bd : ∀ {θ : ℝ}, 0 < θ → θ < Real.pi → ∀ k : ℤ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ, ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (k : ℤ) :
    IntegrableOn (fun s : ℝ ↦
        ‖((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ k *
          κ ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)))‖)
      (Set.Ioi (0 : ℝ)) := by
  set θ : ℝ := (|α| + Real.pi) / 2
  have hθ0 : 0 < θ := by dsimp [θ]; linarith [abs_nonneg α, Real.pi_pos]
  have hθ : θ < Real.pi := by dsimp [θ]; linarith
  obtain ⟨C, _, hC⟩ := hκ_bd hθ0 hθ k
  have hmaj : IntegrableOn (fun s : ℝ ↦ C / (1 + s) ^ 2) (Set.Ioi (0 : ℝ)) := by
    have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
    have hpre : (fun t : ℝ ↦ t + 1) ⁻¹' Set.Ioi 1 = Set.Ioi 0 := by ext t; simp [Set.mem_Ioi]
    have hmp := (measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
      (measurableEmbedding_addRight (1 : ℝ)) (f := fun u : ℝ ↦ u ^ (-2 : ℝ)) (s := Set.Ioi 1)
    rw [hpre] at hmp
    have h1 : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-2 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      (hmp.mpr h0).congr_fun (fun t _ ↦ by dsimp [Function.comp_def]; rw [add_comm])
        measurableSet_Ioi
    exact (h1.const_mul C).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      have ht1 : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      dsimp only
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht1.le, Real.rpow_natCast,
        div_eq_mul_inv])
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦
      ‖((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ k *
        κ ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)))‖) (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (fun s : ℝ ↦
        ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ k *
          κ ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)))) (Set.Ioi 0) := by
      intro s hs
      have hs_pos : 0 < s := Set.mem_Ioi.mp hs
      have hsr_slit := ray_mem_slitPlane hα hs_pos
      have hsr0 := Complex.slitPlane_ne_zero hsr_slit
      have hd_mul : DifferentiableAt ℂ
          (fun x : ℂ ↦ x * Complex.exp (-Complex.I * (α : ℂ))) (s : ℂ) :=
        differentiableAt_fun_id.mul_const _
      have hd_pow : DifferentiableAt ℂ
          (fun x : ℂ ↦ (x * Complex.exp (-Complex.I * (α : ℂ))) ^ k) (s : ℂ) :=
        hd_mul.zpow (Or.inl hsr0)
      have hd_kap : DifferentiableAt ℂ
          (fun x : ℂ ↦ κ (x * Complex.exp (-Complex.I * (α : ℂ)))) (s : ℂ) :=
        (hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hsr_slit)).comp (s : ℂ) hd_mul
      exact (hd_pow.mul hd_kap).continuousAt.comp_continuousWithinAt
        Complex.continuous_ofReal.continuousWithinAt
    exact hcont.norm.aestronglyMeasurable measurableSet_Ioi
  refine hmaj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs_pos : 0 < s := Set.mem_Ioi.mp hs
  have hnorm_sr : ‖(s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))‖ = s := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
      show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [norm_norm]
  conv_rhs => rw [← hnorm_sr]
  exact hC _ (ray_mem_openSector hα hs_pos)

private lemma differentiableOn_vHyperRot_of_kappa {q α : ℝ} (hq0 : 0 < q) (hα : |α| < Real.pi)
    {κ : ℂ → ℂ} (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (hκ_bd : ∀ {θ : ℝ}, 0 < θ → θ < Real.pi → ∀ k : ℤ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ, ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (n : ℕ) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * Complex.exp ((n : ℂ) * w) *
        ∫ s in Set.Ioi (0 : ℝ),
          ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
            κ ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) /
            (1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
            Complex.exp (-Complex.I * (α : ℂ)))
      {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α} := by
  intro w₀ hw₀
  set e : ℂ := Complex.exp (-Complex.I * (α : ℂ))
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]
    rw [show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  set δ : ℝ := min (w₀.im - (α - Real.pi)) (Real.pi + α - w₀.im) / 2
  have hδ0 : 0 < δ := by
    dsimp [δ]; exact half_pos (lt_min (sub_pos.mpr hw₀.1) (sub_pos.mpr hw₀.2))
  have hδ_lt : δ < Real.pi := by
    dsimp [δ]
    have h1 : min (w₀.im - (α - Real.pi)) (Real.pi + α - w₀.im) ≤ Real.pi := by
      linarith [min_le_left (w₀.im - (α - Real.pi)) (Real.pi + α - w₀.im),
        min_le_right (w₀.im - (α - Real.pi)) (Real.pi + α - w₀.im)]
    linarith [Real.pi_pos]
  set r : ℝ := δ / 2
  have hr_eq : r = δ / 2 := rfl
  have hr0 : 0 < r := half_pos hδ0
  have hball_im : ∀ w ∈ Metric.ball w₀ r, α - Real.pi + δ < w.im ∧ w.im < Real.pi + α - δ := by
    intro w hw
    have h1 : |w.im - w₀.im| < r := (Complex.abs_im_le_norm (w - w₀)).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
    have him := abs_lt.mp h1
    have hd1 : 2 * δ ≤ w₀.im - (α - Real.pi) := by
      dsimp [δ]; linarith [min_le_left (w₀.im - (α - Real.pi)) (Real.pi + α - w₀.im)]
    have hd2 : 2 * δ ≤ Real.pi + α - w₀.im := by
      dsimp [δ]; linarith [min_le_right (w₀.im - (α - Real.pi)) (Real.pi + α - w₀.im)]
    exact ⟨by linarith, by linarith⟩
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith)
  let F : ℂ → ℝ → ℂ := fun w s ↦
    ((s : ℂ) * e) ^ ((n : ℤ) - 1) * κ ((s : ℂ) * e) /
      (1 + (s : ℂ) * e * (q : ℂ) * Complex.exp w) * e
  let F' : ℂ → ℝ → ℂ := fun w s ↦
    -(((s : ℂ) * e) ^ ((n : ℤ) - 1) * κ ((s : ℂ) * e) * e) *
        ((s : ℂ) * e * (q : ℂ) * Complex.exp w) /
      (1 + (s : ℂ) * e * (q : ℂ) * Complex.exp w) ^ 2
  let bound : ℝ → ℝ := fun s ↦
    (q * Real.exp (w₀.re + r) / Real.sin (δ / 2) ^ 2) *
      ‖((s : ℂ) * e) ^ (n : ℤ) * κ ((s : ℂ) * e)‖
  have hray_diff : ∀ w ∈ Metric.ball w₀ r, ∀ s : ℝ, 0 < s →
      DifferentiableAt ℂ (fun x : ℂ ↦ (x * e) ^ ((n : ℤ) - 1) * κ (x * e)) (s : ℂ) ∧
        DifferentiableAt ℂ (fun x : ℂ ↦ 1 + x * e * (q : ℂ) * Complex.exp w) (s : ℂ) ∧
        1 + (s : ℂ) * e * (q : ℂ) * Complex.exp w ≠ 0 := fun w hw s hs_pos ↦ by
    have ⟨hw_lo, hw_hi⟩ := hball_im w hw
    have hsr_slit := ray_mem_slitPlane hα hs_pos
    have hden_ne : 1 + (s : ℂ) * e * (q : ℂ) * Complex.exp w ≠ 0 := by
      have hlow := one_add_ray_mul_q_exp_lower hq0 hδ0 hδ_lt hw_lo hw_hi hs_pos
      intro h0; rw [h0, norm_zero] at hlow; linarith
    have hd_mul : DifferentiableAt ℂ (fun x : ℂ ↦ x * e) (s : ℂ) :=
      differentiableAt_fun_id.mul_const e
    exact ⟨(hd_mul.zpow (Or.inl (Complex.slitPlane_ne_zero hsr_slit))).mul
        ((hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hsr_slit)).comp (s : ℂ)
          hd_mul),
      (((hd_mul.mul_const (q : ℂ)).mul_const (Complex.exp w)).const_add 1), hden_ne⟩
  have hmeas : ∀ w ∈ Metric.ball w₀ r,
      AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 0)) := fun w hw ↦ by
    refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioi
    obtain ⟨hd_num, hd_den, hden_ne⟩ := hray_diff w hw s (Set.mem_Ioi.mp hs)
    exact ((hd_num.div hd_den hden_ne).mul_const e).continuousAt.comp_continuousWithinAt
      Complex.continuous_ofReal.continuousWithinAt
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 0)) :=
    Eventually.mono (Metric.ball_mem_nhds w₀ hr0) hmeas
  have hF_int : Integrable (F w₀) (volume.restrict (Set.Ioi 0)) := by
    have ⟨hw_lo, hw_hi⟩ := hball_im w₀ (Metric.mem_ball_self hr0)
    have hbase := integrableOn_ray_zpow_kappa hα hκ_diff hκ_bd ((n : ℤ) - 1)
    refine (hbase.const_mul (Real.sin (δ / 2))⁻¹).mono' (hmeas w₀ (Metric.mem_ball_self hr0)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hlow := one_add_ray_mul_q_exp_lower hq0 hδ0 hδ_lt hw_lo hw_hi (Set.mem_Ioi.mp hs)
    dsimp [F]; rw [norm_mul, he_norm, mul_one, norm_div, div_eq_mul_inv, mul_comm _ ‖1 + _‖⁻¹]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hsin_pos hlow) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioi
    obtain ⟨hd_num0, hd_den0, hden_ne⟩ :=
      hray_diff w₀ (Metric.mem_ball_self hr0) s (Set.mem_Ioi.mp hs)
    have hd_num := ((hd_num0.mul_const e).neg).mul
      (((differentiableAt_fun_id.mul_const e).mul_const (q : ℂ)).mul_const (Complex.exp w₀))
    exact (hd_num.div (hd_den0.pow 2) (pow_ne_zero 2 hden_ne)).continuousAt.comp_continuousWithinAt
      Complex.continuous_ofReal.continuousWithinAt
  have bound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_ray_zpow_kappa hα hκ_diff hκ_bd (n : ℤ)).const_mul _
  have h_bound : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ w ∈ Metric.ball w₀ r,
      ‖F' w s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    have hsr0 : (s : ℂ) * e ≠ 0 := Complex.slitPlane_ne_zero (ray_mem_slitPlane hα hs_pos)
    have ⟨hw_lo, hw_hi⟩ := hball_im w hw
    have hlow := one_add_ray_mul_q_exp_lower hq0 hδ0 hδ_lt hw_lo hw_hi hs_pos
    have hexp_le : ‖Complex.exp w‖ ≤ Real.exp (w₀.re + r) := by
      have h1 : |w.re - w₀.re| < r := (Complex.abs_re_le_norm (w - w₀)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by linarith [(abs_lt.mp h1).2])
    have hpow_mul : ((s : ℂ) * e) ^ ((n : ℤ) - 1) * ((s : ℂ) * e) = ((s : ℂ) * e) ^ (n : ℤ) := by
      rw [← zpow_add_one₀ hsr0]; congr 1; ring
    have hnum_eq : -(((s : ℂ) * e) ^ ((n : ℤ) - 1) * κ ((s : ℂ) * e) * e) *
          ((s : ℂ) * e * (q : ℂ) * Complex.exp w) =
        -(((s : ℂ) * e) ^ (n : ℤ) * κ ((s : ℂ) * e)) * (e * (q : ℂ) * Complex.exp w) := by
      rw [← hpow_mul]; ring
    have heq_norm : ‖e * (q : ℂ) * Complex.exp w‖ = q * ‖Complex.exp w‖ := by
      rw [norm_mul, norm_mul, he_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    dsimp [F', bound]
    rw [norm_div, hnum_eq, norm_mul, norm_neg, heq_norm, norm_pow]
    have hnum_le : ‖((s : ℂ) * e) ^ (n : ℤ) * κ ((s : ℂ) * e)‖ * (q * ‖Complex.exp w‖) ≤
        ‖((s : ℂ) * e) ^ (n : ℤ) * κ ((s : ℂ) * e)‖ * (q * Real.exp (w₀.re + r)) := by gcongr
    have hden_sq : Real.sin (δ / 2) ^ 2 ≤ ‖1 + (s : ℂ) * e * (q : ℂ) * Complex.exp w‖ ^ 2 := by
      gcongr
    exact (div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hsin_pos) hden_sq).trans_eq
      (by ring)
  have h_diff : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ w ∈ Metric.ball w₀ r,
      HasDerivAt (F · s) (F' w s) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
    have ⟨hw_lo, hw_hi⟩ := hball_im w hw
    have hden_ne : 1 + (s : ℂ) * e * (q : ℂ) * Complex.exp w ≠ 0 := by
      have hlow := one_add_ray_mul_q_exp_lower hq0 hδ0 hδ_lt hw_lo hw_hi (Set.mem_Ioi.mp hs)
      intro h0; rw [h0, norm_zero] at hlow; linarith
    have hd_den : HasDerivAt (fun x : ℂ ↦ 1 + (s : ℂ) * e * (q : ℂ) * Complex.exp x)
        ((s : ℂ) * e * (q : ℂ) * Complex.exp w) w := by
      simpa [mul_assoc] using
        ((Complex.hasDerivAt_exp w).const_mul ((s : ℂ) * e * (q : ℂ))).const_add 1
    have hd_div := (hasDerivAt_const w (((s : ℂ) * e) ^ ((n : ℤ) - 1) * κ ((s : ℂ) * e) * e)).div
      hd_den hden_ne
    exact (hd_div.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp [F]; ring)).congr_deriv (by dsimp [F']; ring)
  have hint_deriv :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hr0)
      hF_meas hF_int hF'_meas h_bound bound_int h_diff).2
  have hd_pre : DifferentiableAt ℂ
      (fun w : ℂ ↦ (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * Complex.exp ((n : ℂ) * w)) w₀ :=
    (((differentiableAt_fun_id.const_mul (n : ℂ)).cexp).const_mul _)
  exact (hd_pre.mul hint_deriv.differentiableAt).differentiableWithinAt

/-- Analyticity of `vHyperRotE` on the open strip
$\{\alpha - \pi < \mathrm{Im}(w) < \pi + \alpha\}$ ($|\alpha| < \pi$), extending $v_{n,E}(e^w)$
across the branch cuts $\mathrm{Im}(w) = \pm\pi$. -/
theorem differentiableOn_vHyperRotE_of_abs {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : |α| < Real.pi) (n : ℕ) :
    DifferentiableOn ℂ (vHyperRotE q n α) {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α} := by
  have heq : vHyperRotE q n α = fun w : ℂ ↦
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * Complex.exp ((n : ℂ) * w) *
        ∫ s in Set.Ioi (0 : ℝ),
          ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
            kappaE q ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) /
            (1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
            Complex.exp (-Complex.I * (α : ℂ)) := funext (vHyperRotE_def q n α)
  rw [heq]
  exact differentiableOn_vHyperRot_of_kappa hq0 hα (differentiableOn_kappaE_slitPlane hq0 hq1)
    (fun hθ0 hθ k ↦ kappaE_superpoly_bound hq0 hq1 hθ0.le hθ k) n

/-- Analyticity of `vHyperRotE` on the open strip
$\{\alpha - \pi < \mathrm{Im}(w) < \pi + \alpha\}$ ($0 < \alpha < \pi$), extending $v_{n,E}(e^w)$
across the branch cut $\mathrm{Im}(w) = \pi$. -/
theorem differentiableOn_vHyperRotE {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα0 : 0 < α)
    (hα : α < Real.pi) (n : ℕ) :
    DifferentiableOn ℂ (vHyperRotE q n α) {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α} :=
  differentiableOn_vHyperRotE_of_abs hq0 hq1 (abs_lt.mpr ⟨by linarith [Real.pi_pos], hα⟩) n

/-- Analyticity of `vHyperRotTheta` on the open strip
$\{\alpha - \pi < \mathrm{Im}(w) < \pi + \alpha\}$ ($|\alpha| < \pi$), extending
$v_{n,\theta}(e^w)$ across the branch cuts $\mathrm{Im}(w) = \pm\pi$. -/
theorem differentiableOn_vHyperRotTheta_of_abs {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : |α| < Real.pi) (n : ℕ) :
    DifferentiableOn ℂ (vHyperRotTheta q n α)
      {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α} := by
  have heq : vHyperRotTheta q n α = fun w : ℂ ↦
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * Complex.exp ((n : ℂ) * w) *
        ∫ s in Set.Ioi (0 : ℝ),
          ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
            kappaTheta q ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) /
            (1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
            Complex.exp (-Complex.I * (α : ℂ)) := funext (vHyperRotTheta_def q n α)
  rw [heq]
  exact differentiableOn_vHyperRot_of_kappa hq0 hα (differentiableOn_kappaTheta_slitPlane hq0 hq1)
    (fun hθ0 hθ k ↦ kappaTheta_superpoly_bound hq0 hq1 hθ0 hθ k) n

/-- Analyticity of `vHyperRotTheta` on the open strip
$\{\alpha - \pi < \mathrm{Im}(w) < \pi + \alpha\}$ ($0 < \alpha < \pi$), extending
$v_{n,\theta}(e^w)$ across the branch cut $\mathrm{Im}(w) = \pi$. -/
theorem differentiableOn_vHyperRotTheta {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα0 : 0 < α)
    (hα : α < Real.pi) (n : ℕ) :
    DifferentiableOn ℂ (vHyperRotTheta q n α)
      {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α} :=
  differentiableOn_vHyperRotTheta_of_abs hq0 hq1 (abs_lt.mpr ⟨by linarith [Real.pi_pos], hα⟩) n

private lemma norm_exp_mul_kappa_le {α : ℝ} (hα : |α| < Real.pi) {κ : ℂ → ℂ}
    (hκ_bd : ∀ {θ : ℝ}, 0 < θ → θ < Real.pi → ∀ k : ℤ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ, ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : ℂ, |ζ.im| ≤ |α| →
      ‖Complex.exp ((n : ℂ) * ζ) * κ (Complex.exp ζ)‖ ≤ C * Real.exp (-|ζ.re|) := by
  set θ : ℝ := (|α| + Real.pi) / 2
  have hθ0 : 0 < θ := by dsimp [θ]; linarith [abs_nonneg α, Real.pi_pos]
  have hθ : θ < Real.pi := by dsimp [θ]; linarith
  obtain ⟨C₁, hC₁, hbd1⟩ := hκ_bd hθ0 hθ ((n : ℤ) + 1)
  obtain ⟨C₂, hC₂, hbd2⟩ := hκ_bd hθ0 hθ ((n : ℤ) - 1)
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun ζ hζ ↦ ?_⟩
  have hmem : Complex.exp ζ ∈ Complex.openSector θ :=
    exp_mem_openSector_of_im_lt (hζ.trans_lt (by dsimp [θ]; linarith))
  have hexp0 : Complex.exp ζ ≠ 0 := Complex.exp_ne_zero ζ
  have hexp_n : Complex.exp ((n : ℂ) * ζ) = (Complex.exp ζ) ^ (n : ℤ) := by
    rw [zpow_natCast, ← Complex.exp_nat_mul]
  have h1 : ‖Complex.exp ((n : ℂ) * ζ) * κ (Complex.exp ζ)‖ ≤ C₁ * Real.exp (-ζ.re) := by
    have heq : Complex.exp ((n : ℂ) * ζ) * κ (Complex.exp ζ) =
        (Complex.exp ζ)⁻¹ * ((Complex.exp ζ) ^ ((n : ℤ) + 1) * κ (Complex.exp ζ)) := by
      rw [hexp_n, zpow_add_one₀ hexp0]
      rw [show (Complex.exp ζ) ^ (n : ℤ) * κ (Complex.exp ζ) = (Complex.exp ζ)⁻¹ *
        ((Complex.exp ζ) ^ (n : ℤ) * Complex.exp ζ * κ (Complex.exp ζ)) by
          field_simp [hexp0]]
    rw [heq, norm_mul, norm_inv, Complex.norm_exp, ← Real.exp_neg]
    have hdenom : (1 : ℝ) ≤ (1 + Real.exp ζ.re) ^ 2 := by nlinarith [Real.exp_pos ζ.re]
    calc Real.exp (-ζ.re) * ‖(Complex.exp ζ) ^ ((n : ℤ) + 1) * κ (Complex.exp ζ)‖
        ≤ Real.exp (-ζ.re) * (C₁ / (1 + ‖Complex.exp ζ‖) ^ 2) := by gcongr; exact hbd1 _ hmem
      _ ≤ Real.exp (-ζ.re) * C₁ := by gcongr; rw [Complex.norm_exp]; exact div_le_self hC₁ hdenom
      _ = C₁ * Real.exp (-ζ.re) := by ring
  have h2 : ‖Complex.exp ((n : ℂ) * ζ) * κ (Complex.exp ζ)‖ ≤ C₂ * Real.exp ζ.re := by
    have heq : Complex.exp ((n : ℂ) * ζ) * κ (Complex.exp ζ) =
        Complex.exp ζ * ((Complex.exp ζ) ^ ((n : ℤ) - 1) * κ (Complex.exp ζ)) := by
      rw [hexp_n, show (Complex.exp ζ) ^ (n : ℤ) * κ (Complex.exp ζ) =
        (Complex.exp ζ * (Complex.exp ζ) ^ ((n : ℤ) - 1)) * κ (Complex.exp ζ) by
          rw [← zpow_one_add₀ hexp0, add_sub_cancel]]
      ring
    rw [heq, norm_mul, Complex.norm_exp]
    have hdenom : (1 : ℝ) ≤ (1 + Real.exp ζ.re) ^ 2 := by nlinarith [Real.exp_pos ζ.re]
    calc Real.exp ζ.re * ‖(Complex.exp ζ) ^ ((n : ℤ) - 1) * κ (Complex.exp ζ)‖
        ≤ Real.exp ζ.re * (C₂ / (1 + ‖Complex.exp ζ‖) ^ 2) := by gcongr; exact hbd2 _ hmem
      _ ≤ Real.exp ζ.re * C₂ := by gcongr; rw [Complex.norm_exp]; exact div_le_self hC₂ hdenom
      _ = C₂ * Real.exp ζ.re := by ring
  rcases le_total 0 ζ.re with hre | hre
  · rw [abs_of_nonneg hre]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · rw [abs_of_nonpos hre, neg_neg]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma integrable_exp_neg_abs_rs : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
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

private lemma integral_ray_eq_integral_real {q α : ℝ} {κ : ℂ → ℂ} (n : ℕ) (w : ℂ) :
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
  rw [him, Measure.restrict_univ] at hcov
  rw [hcov]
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
  calc (Real.exp x : ℂ) * (Complex.exp ((x : ℂ) - Complex.I * (α : ℂ)) ^ ((n : ℤ) - 1) *
          κ (Complex.exp ((x : ℂ) - Complex.I * (α : ℂ))) /
          (1 + Complex.exp ((x : ℂ) - Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
          Complex.exp (-Complex.I * (α : ℂ)))
      = (Complex.exp ((x : ℂ) - Complex.I * (α : ℂ)) ^ ((n : ℤ) - 1) *
            ((Real.exp x : ℂ) * Complex.exp (-Complex.I * (α : ℂ)))) *
          κ (Complex.exp ((x : ℂ) - Complex.I * (α : ℂ))) /
          (1 + (q : ℂ) * (Complex.exp w * Complex.exp ((x : ℂ) - Complex.I * (α : ℂ)))) := by ring
    _ = _ := by rw [hexp_eq, hpow, Complex.exp_add]

private lemma integral_Ioi_eq_integral_real {q : ℝ} {κ : ℂ → ℂ} (n : ℕ) (w : ℂ) :
    (∫ τ in Set.Ioi (0 : ℝ),
      (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * Complex.exp w)) =
      ∫ x : ℝ,
        Complex.exp ((n : ℂ) * (x : ℂ)) * κ (Complex.exp (x : ℂ)) /
          (1 + (q : ℂ) * Complex.exp (w + (x : ℂ))) := by
  have him : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ Real.exp_pos u, fun ht ↦ ⟨Real.log t, Real.exp_log ht⟩⟩
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun τ : ℝ ↦ (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * Complex.exp w))
  rw [him, Measure.restrict_univ] at hcov
  rw [hcov]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpow : Complex.exp (x : ℂ) ^ ((n : ℤ) - 1) * Complex.exp (x : ℂ) =
      Complex.exp ((n : ℂ) * (x : ℂ)) := by
    rw [← zpow_add_one₀ (Complex.exp_ne_zero _), sub_add_cancel, zpow_natCast,
      ← Complex.exp_nat_mul]
  dsimp only; rw [abs_of_pos (Real.exp_pos x), Complex.real_smul, Complex.ofReal_exp]
  calc Complex.exp (x : ℂ) * (Complex.exp (x : ℂ) ^ ((n : ℤ) - 1) * κ (Complex.exp (x : ℂ)) /
          (1 + Complex.exp (x : ℂ) * (q : ℂ) * Complex.exp w))
      = (Complex.exp (x : ℂ) ^ ((n : ℤ) - 1) * Complex.exp (x : ℂ)) * κ (Complex.exp (x : ℂ)) /
          (1 + (q : ℂ) * (Complex.exp w * Complex.exp (x : ℂ))) := by ring
    _ = _ := by rw [hpow, Complex.exp_add]

private lemma integrable_G_line {q α θ_w : ℝ} (hq0 : 0 < q) (hα : |α| < Real.pi)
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
  have hδ : δ < Real.pi := by
    have : 0 ≤ θ_w := (abs_nonneg _).trans hwy
    dsimp [δ]; linarith
  have hsin_pos : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨C, _, hC⟩ := norm_exp_mul_kappa_le hα hκ_bd n
  have hden_ge : ∀ x : ℝ,
      Real.sin (δ / 2) ≤ ‖1 + (q : ℂ) * Complex.exp (w + ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by
    intro x
    have him : |(w + ((x : ℂ) + (y : ℂ) * Complex.I)).im| < Real.pi - δ := by
      have him_eq : (w + ((x : ℂ) + (y : ℂ) * Complex.I)).im = w.im + y := by
        simp [Complex.add_im, Complex.mul_im]
      rw [him_eq]; exact hwy.trans_lt (by dsimp [δ]; linarith)
    have hmem : (q : ℂ) * Complex.exp (w + ((x : ℂ) + (y : ℂ) * Complex.I)) ∈
        Complex.openSector (Real.pi - δ) := by
      rw [Complex.ofReal_mul_mem_openSector_iff hq0]
      exact exp_mem_openSector_of_im_lt him
    exact one_add_mul_lower_bound_of_mem_openSector hδ0 hδ hmem
  have hcont : Continuous (fun x : ℝ ↦
      Complex.exp ((n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) *
        κ (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)) /
        (1 + (q : ℂ) * Complex.exp (w + ((x : ℂ) + (y : ℂ) * Complex.I)))) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hζ_slit : Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane (by linarith [hα] : (|α| + Real.pi) / 2 ≤ Real.pi)
        (exp_mem_openSector_of_im_lt (by
          rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
          exact hy.trans_lt (by linarith : |α| < (|α| + Real.pi) / 2)))
    have hden_ne : 1 + (q : ℂ) * Complex.exp (w + ((x : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
      intro h0; have h := hden_ge x; rw [h0, norm_zero] at h; linarith
    have hd1 : DifferentiableAt ℂ (fun ζ : ℂ ↦ ζ + (y : ℂ) * Complex.I) (x : ℂ) :=
      differentiableAt_fun_id.add_const _
    have hd_num : DifferentiableAt ℂ (fun ζ : ℂ ↦
        Complex.exp ((n : ℂ) * (ζ + (y : ℂ) * Complex.I)) *
          κ (Complex.exp (ζ + (y : ℂ) * Complex.I))) (x : ℂ) :=
      ((hd1.const_mul (n : ℂ)).cexp).mul
        ((hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hζ_slit)).comp (x : ℂ)
          hd1.cexp)
    have hd_den : DifferentiableAt ℂ (fun ζ : ℂ ↦
        1 + (q : ℂ) * Complex.exp (w + (ζ + (y : ℂ) * Complex.I))) (x : ℂ) :=
      (((hd1.const_add w).cexp).const_mul (q : ℂ)).const_add 1
    exact (hd_num.div hd_den hden_ne).continuousAt.comp Complex.continuous_ofReal.continuousAt
  refine (integrable_exp_neg_abs_rs.const_mul (C / Real.sin (δ / 2))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have him : |((x : ℂ) + (y : ℂ) * Complex.I).im| ≤ |α| := by
    simpa [Complex.add_im, Complex.mul_im] using hy
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  rw [norm_div, div_eq_mul_inv]
  calc ‖Complex.exp ((n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) *
          κ (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I))‖ *
        ‖1 + (q : ℂ) * Complex.exp (w + ((x : ℂ) + (y : ℂ) * Complex.I))‖⁻¹
      ≤ (C * Real.exp (-|x|)) * (Real.sin (δ / 2))⁻¹ :=
        mul_le_mul (by simpa [hre] using hC _ him) (inv_anti₀ hsin_pos (hden_ge x))
          (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    _ = C / Real.sin (δ / 2) * Real.exp (-|x|) := by ring

private lemma vHyperRot_eq_vHyper_of_kappa {q α : ℝ} (hq0 : 0 < q) (hα0 : 0 < α)
    (hα : α < Real.pi) {κ : ℂ → ℂ} (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (hκ_bd : ∀ {θ : ℝ}, 0 < θ → θ < Real.pi → ∀ k : ℤ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ, ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (n : ℕ) {w : ℂ} (hw0 : 0 < w.im) (hw_pi : w.im < Real.pi) :
    (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * Complex.exp ((n : ℂ) * w) *
        (∫ s in Set.Ioi (0 : ℝ),
          ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
            κ ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) /
            (1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) * Complex.exp w) *
            Complex.exp (-Complex.I * (α : ℂ))) =
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        (∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ ((n : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * Complex.exp w)) / (1 + (t : ℂ))) := by
  have hα_abs : |α| < Real.pi := abs_lt.mpr ⟨by linarith [Real.pi_pos], hα⟩
  have hzw_slit : Complex.exp w ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt (abs_lt.mpr
      ⟨by linarith, hw_pi⟩))
  rw [zpow_mul_kappa_div_one_add_eq hq0 hκ_diff hκ_bd n hzw_slit,
    show (Complex.exp w) ^ n = Complex.exp ((n : ℂ) * w) from (Complex.exp_nat_mul w n).symm,
    integral_ray_eq_integral_real n w, integral_Ioi_eq_integral_real n w]
  congr 1
  set θ_w : ℝ := max (α - w.im) w.im
  have hθ_w : θ_w < Real.pi := max_lt (by linarith) hw_pi
  set δ : ℝ := (Real.pi - θ_w) / 2
  have hδ0 : 0 < δ := half_pos (sub_pos.mpr hθ_w)
  have hδ : δ < Real.pi := by
    have : 0 ≤ θ_w := le_max_of_le_right hw0.le
    dsimp [δ]; linarith
  have hsin_pos : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let G : ℂ → ℂ := fun ζ ↦
    Complex.exp ((n : ℂ) * ζ) * κ (Complex.exp ζ) / (1 + (q : ℂ) * Complex.exp (w + ζ))
  have hG_diff : ∀ M : ℝ, 0 ≤ M → DifferentiableOn ℂ G (Set.uIcc (-M) M ×ℂ Set.uIcc (-α) 0) := by
    intro M _ ζ hζ
    have hζ_im : ζ.im ∈ Set.Icc (-α) 0 := by
      have h := hζ.2; rwa [Set.uIcc_of_le (by linarith)] at h
    have hζ_slit : Complex.exp ζ ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane (by linarith [hα] : (α + Real.pi) / 2 ≤ Real.pi)
        (exp_mem_openSector_of_im_lt
          ((abs_le.mpr ⟨by linarith [hζ_im.1], by linarith [hζ_im.2]⟩).trans_lt
            (by linarith : α < (α + Real.pi) / 2)))
    have hwζ_im : |(w + ζ).im| < Real.pi - δ := by
      have him_eq : (w + ζ).im = w.im + ζ.im := rfl
      rw [him_eq, abs_lt]
      have hlo : -θ_w ≤ w.im + ζ.im := by
        have : -θ_w ≤ -(α - w.im) := neg_le_neg (le_max_left _ _)
        linarith [hζ_im.1]
      have hhi : w.im + ζ.im ≤ θ_w := by linarith [le_max_right (α - w.im) w.im, hζ_im.2]
      dsimp [δ]; exact ⟨by linarith, by linarith⟩
    have hden_ne : 1 + (q : ℂ) * Complex.exp (w + ζ) ≠ 0 := by
      have hmem : (q : ℂ) * Complex.exp (w + ζ) ∈ Complex.openSector (Real.pi - δ) := by
        rw [Complex.ofReal_mul_mem_openSector_iff hq0]
        exact exp_mem_openSector_of_im_lt hwζ_im
      have hlow := one_add_mul_lower_bound_of_mem_openSector hδ0 hδ hmem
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
      ((∫ x : ℝ in (-M)..M, G ((x : ℂ) + (-α : ℝ) * Complex.I)) -
          (∫ x : ℝ in (-M)..M, G ((x : ℂ) + (0 : ℝ) * Complex.I))) +
        (Complex.I • (∫ y : ℝ in (-α)..0, G ((M : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ in (-α)..0, G ((-M : ℂ) + (y : ℂ) * Complex.I))) = 0 := by
    intro M hM
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      ((-M : ℂ) + (-α : ℝ) * Complex.I) ((M : ℂ) + (0 : ℝ) * Complex.I) (by
        simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hG_diff M hM)
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, add_sub_assoc] using hc
  have hint_bot : Integrable (fun x : ℝ ↦ G ((x : ℂ) + (-α : ℝ) * Complex.I)) :=
    integrable_G_line hq0 hα_abs hθ_w hκ_diff hκ_bd n w (-α) (by rw [abs_neg])
      (abs_le.mpr ⟨by linarith [le_max_left (α - w.im) w.im],
        by linarith [le_max_right (α - w.im) w.im]⟩)
  have hint_top : Integrable (fun x : ℝ ↦ G ((x : ℂ) + (0 : ℝ) * Complex.I)) :=
    integrable_G_line hq0 hα_abs hθ_w hκ_diff hκ_bd n w 0 (by simp [abs_nonneg α])
      (by rw [add_zero, abs_of_pos hw0]; exact le_max_right _ _)
  have hbot_lim : Tendsto (fun M : ℝ ↦ ∫ x in (-M)..M, G ((x : ℂ) + (-α : ℝ) * Complex.I))
      atTop (𝓝 (∫ x : ℝ, G ((x : ℂ) + (-α : ℝ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint_bot tendsto_neg_atTop_atBot tendsto_id
  have htop_lim : Tendsto (fun M : ℝ ↦ ∫ x in (-M)..M, G ((x : ℂ) + (0 : ℝ) * Complex.I))
      atTop (𝓝 (∫ x : ℝ, G ((x : ℂ) + (0 : ℝ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint_top tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨C₀, hC₀, hbd⟩ := norm_exp_mul_kappa_le hα_abs hκ_bd n
  have hvert_lim : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun M : ℝ ↦ Complex.I • ∫ y in (-α)..0, G ((sgn * M : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    have hnorm_lim : Tendsto (fun M : ℝ ↦
        ‖Complex.I • ∫ y in (-α)..0, G ((sgn * M : ℂ) + (y : ℂ) * Complex.I)‖) atTop (𝓝 0) := by
      have h_upper : Tendsto (fun M : ℝ ↦ (α * (C₀ / Real.sin (δ / 2))) * Real.exp (-M))
          atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
          (α * (C₀ / Real.sin (δ / 2)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
      rw [norm_smul, Complex.norm_I, one_mul]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (C₀ / Real.sin (δ / 2)) *
          Real.exp (-M)) fun y hy ↦ ?_).trans_eq
        (by rw [sub_neg_eq_add, zero_add, abs_of_pos hα0]; ring)
      have hy_mem : y ∈ Set.Icc (-α) 0 := by
        rw [Set.uIoc_of_le (by linarith)] at hy; exact ⟨hy.1.le, hy.2⟩
      have him_le : |((sgn * M : ℂ) + (y : ℂ) * Complex.I).im| ≤ |α| := by
        simpa [Complex.add_im, Complex.mul_im, abs_of_pos hα0] using
          abs_le.mpr ⟨hy_mem.1, by linarith [hy_mem.2]⟩
      have hre_abs : |((sgn * M : ℂ) + (y : ℂ) * Complex.I).re| = M := by
        simp [Complex.add_re, Complex.mul_re, abs_mul, hsgn, abs_of_nonneg hM]
      have hwζ_im : |(w + ((sgn * M : ℂ) + (y : ℂ) * Complex.I)).im| < Real.pi - δ := by
        have him_eq : (w + ((sgn * M : ℂ) + (y : ℂ) * Complex.I)).im = w.im + y := by
          simp [Complex.add_im, Complex.mul_im]
        rw [him_eq, abs_lt]
        have hlo : -θ_w ≤ w.im + y := by
          have : -θ_w ≤ -(α - w.im) := neg_le_neg (le_max_left _ _)
          linarith [hy_mem.1]
        have hhi : w.im + y ≤ θ_w := by linarith [le_max_right (α - w.im) w.im, hy_mem.2]
        dsimp [δ]; exact ⟨by linarith, by linarith⟩
      have hden_ge : Real.sin (δ / 2) ≤
          ‖1 + (q : ℂ) * Complex.exp (w + ((sgn * M : ℂ) + (y : ℂ) * Complex.I))‖ := by
        have hmem : (q : ℂ) * Complex.exp (w + ((sgn * M : ℂ) + (y : ℂ) * Complex.I)) ∈
            Complex.openSector (Real.pi - δ) := by
          rw [Complex.ofReal_mul_mem_openSector_iff hq0]
          exact exp_mem_openSector_of_im_lt hwζ_im
        exact one_add_mul_lower_bound_of_mem_openSector hδ0 hδ hmem
      have hbd' : ‖Complex.exp ((n : ℂ) * ((sgn * M : ℂ) + (y : ℂ) * Complex.I)) *
            κ (Complex.exp ((sgn * M : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C₀ * Real.exp (-M) := by
        have h0 := hbd _ him_le; rwa [hre_abs] at h0
      dsimp [G]; rw [norm_div]
      exact (div_le_div₀ (by positivity) hbd' hsin_pos hden_ge).trans_eq (by ring)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
  have hvert1 : Tendsto (fun M : ℝ ↦ Complex.I • ∫ y in (-α)..0, G ((M : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by simpa using hvert_lim 1 (by norm_num)
  have hvert_neg1 : Tendsto (fun M : ℝ ↦
      Complex.I • ∫ y in (-α)..0, G ((-M : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using hvert_lim (-1) (by norm_num)
  have hzero : ((∫ x : ℝ, G ((x : ℂ) + (-α : ℝ) * Complex.I)) -
      (∫ x : ℝ, G ((x : ℂ) + (0 : ℝ) * Complex.I))) + (0 - 0) = 0 :=
    tendsto_nhds_unique (((hbot_lim.sub htop_lim).add (hvert1.sub hvert_neg1)).congr'
      (Eventually.mono (eventually_ge_atTop 0) fun M hM ↦ hrect M hM)) tendsto_const_nhds
  have heq_int := sub_eq_zero.mp (by simpa only [sub_zero, add_zero] using hzero)
  have hbot_eq : (∫ x : ℝ, Complex.exp ((n : ℂ) * ((x : ℂ) - Complex.I * (α : ℂ))) *
      κ (Complex.exp ((x : ℂ) - Complex.I * (α : ℂ))) /
      (1 + (q : ℂ) * Complex.exp (w + ((x : ℂ) - Complex.I * (α : ℂ))))) =
      ∫ x : ℝ, G ((x : ℂ) + (-α : ℝ) * Complex.I) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp [G]
      rw [show (x : ℂ) - Complex.I * (α : ℂ) = (x : ℂ) + (-α : ℝ) * Complex.I by push_cast; ring])
  have htop_eq : (∫ x : ℝ, Complex.exp ((n : ℂ) * (x : ℂ)) * κ (Complex.exp (x : ℂ)) /
      (1 + (q : ℂ) * Complex.exp (w + (x : ℂ)))) = ∫ x : ℝ, G ((x : ℂ) + (0 : ℝ) * Complex.I) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by simp [G])
  rw [hbot_eq, htop_eq, heq_int]

/-- Analytic identity `vHyperRotE q n α w = vHyperE q n (Complex.exp w)` on the principal strip
$\{0 < \mathrm{Im}(w) < \pi\}$ for $0 < \alpha < \pi$. -/
theorem vHyperRotE_eq_vHyperE {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα0 : 0 < α)
    (hα : α < Real.pi) (n : ℕ) {w : ℂ} (hw0 : 0 < w.im) (hw_pi : w.im < Real.pi) :
    vHyperRotE q n α w = vHyperE q n (Complex.exp w) := by
  rw [vHyperRotE_def, vHyperE_def]
  exact vHyperRot_eq_vHyper_of_kappa hq0 hα0 hα (differentiableOn_kappaE_slitPlane hq0 hq1)
    (fun hθ0 hθ k ↦ kappaE_superpoly_bound hq0 hq1 hθ0.le hθ k) n hw0 hw_pi

/-- Analytic identity `vHyperRotTheta q n α w = vHyperTheta q n (Complex.exp w)` on the
principal strip $\{0 < \mathrm{Im}(w) < \pi\}$ for $0 < \alpha < \pi$. -/
theorem vHyperRotTheta_eq_vHyperTheta {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα0 : 0 < α)
    (hα : α < Real.pi) (n : ℕ) {w : ℂ} (hw0 : 0 < w.im) (hw_pi : w.im < Real.pi) :
    vHyperRotTheta q n α w = vHyperTheta q n (Complex.exp w) := by
  rw [vHyperRotTheta_def, vHyperTheta_def]
  exact vHyperRot_eq_vHyper_of_kappa hq0 hα0 hα (differentiableOn_kappaTheta_slitPlane hq0 hq1)
    (fun hθ0 hθ k ↦ kappaTheta_superpoly_bound hq0 hq1 hθ0 hθ k) n hw0 hw_pi

private lemma intervalIntegral_inv_add_im_tendsto {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    Tendsto (fun M : ℝ ↦ ∫ x in (-M)..M, ((x : ℂ) - (x₀ : ℂ) + (y₀ : ℂ) * Complex.I)⁻¹)
      atTop (𝓝 (-(if 0 < y₀ then Real.pi else -Real.pi : ℝ) * Complex.I)) := by
  have heq : ∀ M : ℝ, (∫ x in (-M)..M, ((x : ℂ) - (x₀ : ℂ) + (y₀ : ℂ) * Complex.I)⁻¹) =
      (((∫ x in (-M - x₀)..(M - x₀), x / (x ^ 2 + y₀ ^ 2) : ℝ) : ℂ) -
        ((∫ x in (-M - x₀)..(M - x₀), y₀ / (x ^ 2 + y₀ ^ 2) : ℝ) : ℂ) * Complex.I) := by
    intro M
    have hsplit : (fun x : ℝ ↦ ((x : ℂ) - (x₀ : ℂ) + (y₀ : ℂ) * Complex.I)⁻¹) =
        fun x : ℝ ↦ (((x - x₀) / ((x - x₀) ^ 2 + y₀ ^ 2) : ℝ) : ℂ) -
          (((y₀ / ((x - x₀) ^ 2 + y₀ ^ 2) : ℝ) : ℂ) * Complex.I) := by
      ext x
      have hne : (x - x₀) ^ 2 + y₀ ^ 2 ≠ 0 := by positivity
      have hne_c : (((x - x₀) ^ 2 + y₀ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      have hmul : (((x : ℂ) - (x₀ : ℂ)) + (y₀ : ℂ) * Complex.I) *
          ((((x - x₀) / ((x - x₀) ^ 2 + y₀ ^ 2) : ℝ) : ℂ) -
            (((y₀ / ((x - x₀) ^ 2 + y₀ ^ 2) : ℝ) : ℂ) * Complex.I)) = 1 := by
        rw [Complex.ofReal_div, Complex.ofReal_div]; field_simp [hne_c]
        push_cast; ring_nf; simp [Complex.I_sq]
      exact inv_eq_of_mul_eq_one_right hmul
    have hy₀_sq : 0 < y₀ ^ 2 := sq_pos_of_ne_zero hy₀
    have hdn : ∀ x : ℝ, (x - x₀) ^ 2 + y₀ ^ 2 ≠ 0 :=
      fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) hy₀_sq).ne'
    have hc1 : Continuous fun x : ℝ ↦ (x - x₀) / ((x - x₀) ^ 2 + y₀ ^ 2) :=
      (continuous_id.sub continuous_const).div
        (((continuous_id.sub continuous_const).pow 2).add continuous_const) hdn
    have hc2 : Continuous fun x : ℝ ↦ y₀ / ((x - x₀) ^ 2 + y₀ ^ 2) :=
      continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const) hdn
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ (((x - x₀) / ((x - x₀) ^ 2 + y₀ ^ 2) : ℝ) : ℂ))
        volume (-M) M := (Complex.continuous_ofReal.comp hc1).intervalIntegrable (-M) M
    have hint2 : IntervalIntegrable
        (fun x : ℝ ↦ (((y₀ / ((x - x₀) ^ 2 + y₀ ^ 2) : ℝ) : ℂ) * Complex.I)) volume (-M) M :=
      ((Complex.continuous_ofReal.comp hc2).mul continuous_const).intervalIntegrable (-M) M
    rw [hsplit, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t / (t ^ 2 + y₀ ^ 2)) x₀,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ y₀ / (t ^ 2 + y₀ ^ 2)) x₀]
  simp_rw [heq]
  have hy₀_sq : 0 < y₀ ^ 2 := sq_pos_of_ne_zero hy₀
  have hre_val : ∀ M : ℝ, (∫ x in (-M - x₀)..(M - x₀), x / (x ^ 2 + y₀ ^ 2)) =
      (1 / 2) * Real.log (((M - x₀) ^ 2 + y₀ ^ 2) / ((-M - x₀) ^ 2 + y₀ ^ 2)) := fun M ↦ by
    have hderiv : ∀ x ∈ Set.uIcc (-M - x₀) (M - x₀),
        HasDerivAt (fun t : ℝ ↦ (1 / 2) * Real.log (t ^ 2 + y₀ ^ 2)) (x / (x ^ 2 + y₀ ^ 2)) x := by
      intro x _
      have hne : x ^ 2 + y₀ ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg x) hy₀_sq).ne'
      refine ((((hasDerivAt_id x).pow 2).add_const (y₀ ^ 2)).log hne |>.const_mul
        (1 / 2 : ℝ)).congr_deriv (by dsimp; field_simp [hne])
    have hint : IntervalIntegrable (fun x : ℝ ↦ x / (x ^ 2 + y₀ ^ 2)) volume (-M - x₀) (M - x₀) :=
      Continuous.intervalIntegrable (continuous_id.div ((continuous_id.pow 2).add continuous_const)
        fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) hy₀_sq).ne') _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← mul_sub,
      ← Real.log_div (add_pos_of_nonneg_of_pos (sq_nonneg _) hy₀_sq).ne'
        (add_pos_of_nonneg_of_pos (sq_nonneg _) hy₀_sq).ne']
  have him_val : ∀ M : ℝ, (∫ x in (-M - x₀)..(M - x₀), y₀ / (x ^ 2 + y₀ ^ 2)) =
      Real.arctan ((M - x₀) / y₀) - Real.arctan ((-M - x₀) / y₀) := fun M ↦ by
    have hderiv : ∀ x ∈ Set.uIcc (-M - x₀) (M - x₀),
        HasDerivAt (fun t : ℝ ↦ Real.arctan (t / y₀)) (y₀ / (x ^ 2 + y₀ ^ 2)) x := by
      intro x _
      refine ((hasDerivAt_id x).div_const y₀).arctan.congr_deriv (by dsimp; field_simp [hy₀]; ring)
    have hint : IntervalIntegrable (fun x : ℝ ↦ y₀ / (x ^ 2 + y₀ ^ 2)) volume (-M - x₀) (M - x₀) :=
      Continuous.intervalIntegrable (continuous_const.div
        ((continuous_id.pow 2).add continuous_const)
        fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) hy₀_sq).ne') _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hre_lim : Tendsto (fun M : ℝ ↦ ∫ x in (-M - x₀)..(M - x₀), x / (x ^ 2 + y₀ ^ 2))
      atTop (𝓝 0) := by
    simp_rw [hre_val]
    have hratio : Tendsto (fun M : ℝ ↦ ((M - x₀) ^ 2 + y₀ ^ 2) / ((-M - x₀) ^ 2 + y₀ ^ 2))
        atTop (𝓝 1) := by
      have heq_r : ∀ᶠ M in atTop, ((M - x₀) ^ 2 + y₀ ^ 2) / ((-M - x₀) ^ 2 + y₀ ^ 2) =
          ((1 - x₀ / M) ^ 2 + y₀ ^ 2 / M ^ 2) / ((1 + x₀ / M) ^ 2 + y₀ ^ 2 / M ^ 2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
        field_simp [hM.ne', hM2]; ring
      refine Tendsto.congr' (heq_r.mono fun _ h ↦ h.symm) ?_
      have h0 : Tendsto (fun M : ℝ ↦ x₀ / M) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have h02 : Tendsto (fun M : ℝ ↦ y₀ ^ 2 / M ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hlim : Tendsto (fun M : ℝ ↦ ((1 - x₀ / M) ^ 2 + y₀ ^ 2 / M ^ 2) /
            ((1 + x₀ / M) ^ 2 + y₀ ^ 2 / M ^ 2)) atTop
          (𝓝 (((1 - 0) ^ 2 + 0) / ((1 + 0) ^ 2 + 0))) :=
        (((tendsto_const_nhds.sub h0).pow 2).add h02).div
          (((tendsto_const_nhds.add h0).pow 2).add h02) (by norm_num)
      simpa using hlim
    simpa [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio |>.const_mul
      (1 / 2 : ℝ)
  have him_lim : Tendsto (fun M : ℝ ↦ ∫ x in (-M - x₀)..(M - x₀), y₀ / (x ^ 2 + y₀ ^ 2))
      atTop (𝓝 (if 0 < y₀ then Real.pi else -Real.pi)) := by
    simp_rw [him_val]
    have hsub_atTop : Tendsto (fun M : ℝ ↦ M - x₀) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + x₀, fun M hM ↦ by linarith⟩
    rcases lt_or_gt_of_ne hy₀ with hneg | hpos
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hneg.le h))]
      have ht1 : Tendsto (fun M : ℝ ↦ (M - x₀) / y₀) atTop atBot :=
        hsub_atTop.atTop_div_const_of_neg hneg
      have ht2 : Tendsto (fun M : ℝ ↦ (-M - x₀) / y₀) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦
          ⟨-b * y₀ - x₀, fun M hM ↦ (le_div_iff_of_neg hneg).mpr (by linarith)⟩
      have ha1 : Tendsto (fun M : ℝ ↦ Real.arctan ((M - x₀) / y₀)) atTop (𝓝 (-(Real.pi / 2))) :=
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ht1
      have ha2 : Tendsto (fun M : ℝ ↦ Real.arctan ((-M - x₀) / y₀)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht2
      simpa [show -(Real.pi / 2) - Real.pi / 2 = -Real.pi by ring] using ha1.sub ha2
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos))]
      have ht1 : Tendsto (fun M : ℝ ↦ (M - x₀) / y₀) atTop atTop :=
        hsub_atTop.atTop_div_const hpos
      have ht2 : Tendsto (fun M : ℝ ↦ (-M - x₀) / y₀) atTop atBot :=
        Filter.tendsto_atTop_atBot.mpr fun b ↦
          ⟨-b * y₀ - x₀, fun M hM ↦ (div_le_iff₀ hpos).mpr (by linarith)⟩
      have ha1 : Tendsto (fun M : ℝ ↦ Real.arctan ((M - x₀) / y₀)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht1
      have ha2 : Tendsto (fun M : ℝ ↦ Real.arctan ((-M - x₀) / y₀)) atTop (𝓝 (-(Real.pi / 2))) :=
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ht2
      simpa [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] using ha1.sub ha2
  have hfin := (Complex.continuous_ofReal.tendsto 0 |>.comp hre_lim).sub
    ((Complex.continuous_ofReal.tendsto _ |>.comp him_lim).mul
      (tendsto_const_nhds (x := Complex.I)))
  have heq_lim : ((0 : ℝ) : ℂ) - ((if 0 < y₀ then Real.pi else -Real.pi : ℝ) : ℂ) * Complex.I =
      -((if 0 < y₀ then Real.pi else -Real.pi : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_zero, zero_sub, neg_mul]
  rwa [← heq_lim]

private lemma tendsto_rect_inv_sub_pole {α : ℝ} (hα0 : 0 < α) (ζ_star : ℂ)
    (hlo : -α < ζ_star.im) (hhi : ζ_star.im < 0) :
    Tendsto (fun M : ℝ ↦
      ((∫ x in (-M)..M, ((x : ℂ) + (-α : ℝ) * Complex.I - ζ_star)⁻¹) -
          (∫ x in (-M)..M, ((x : ℂ) + (0 : ℝ) * Complex.I - ζ_star)⁻¹)) +
        (Complex.I • (∫ y in (-α)..0, ((M : ℂ) + (y : ℂ) * Complex.I - ζ_star)⁻¹) -
          Complex.I • (∫ y in (-α)..0, ((-M : ℂ) + (y : ℂ) * Complex.I - ζ_star)⁻¹)))
      atTop (𝓝 (2 * Real.pi * Complex.I)) := by
  have hy1 : -α - ζ_star.im < 0 := by linarith
  have hy2 : 0 < -ζ_star.im := by linarith
  have hbot : Tendsto (fun M : ℝ ↦ ∫ x in (-M)..M, ((x : ℂ) + (-α : ℝ) * Complex.I - ζ_star)⁻¹)
      atTop (𝓝 (Real.pi * Complex.I)) := by
    have heq : (fun M : ℝ ↦ ∫ x in (-M)..M, ((x : ℂ) + (-α : ℝ) * Complex.I - ζ_star)⁻¹) =
        fun M : ℝ ↦ ∫ x in (-M)..M,
          ((x : ℂ) - (ζ_star.re : ℂ) + ((-α - ζ_star.im : ℝ) : ℂ) * Complex.I)⁻¹ := by
      ext M; refine intervalIntegral.integral_congr fun x _ ↦ ?_
      congr 1; apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [heq]
    have ht := intervalIntegral_inv_add_im_tendsto (x₀ := ζ_star.re) hy1.ne
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hy1.le h)), Complex.ofReal_neg,
      neg_neg] at ht
    exact ht
  have htop : Tendsto (fun M : ℝ ↦ ∫ x in (-M)..M, ((x : ℂ) + (0 : ℝ) * Complex.I - ζ_star)⁻¹)
      atTop (𝓝 (-(Real.pi : ℂ) * Complex.I)) := by
    have heq : (fun M : ℝ ↦ ∫ x in (-M)..M, ((x : ℂ) + (0 : ℝ) * Complex.I - ζ_star)⁻¹) =
        fun M : ℝ ↦ ∫ x in (-M)..M,
          ((x : ℂ) - (ζ_star.re : ℂ) + ((-ζ_star.im : ℝ) : ℂ) * Complex.I)⁻¹ := by
      ext M; refine intervalIntegral.integral_congr fun x _ ↦ ?_
      congr 1; apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [heq]
    have ht := intervalIntegral_inv_add_im_tendsto (x₀ := ζ_star.re) hy2.ne'
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy2))] at ht
    exact ht
  have hvert : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun M : ℝ ↦
        Complex.I • ∫ y in (-α)..0, ((sgn * M : ℂ) + (y : ℂ) * Complex.I - ζ_star)⁻¹)
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun M : ℝ ↦ α / (M - |ζ_star.re|)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + |ζ_star.re|, fun M hM ↦ by linarith⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (|ζ_star.re|)] with M hM
    rw [norm_smul, Complex.norm_I, one_mul]
    have hM0 : 0 < M - |ζ_star.re| := sub_pos.mpr hM
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (M - |ζ_star.re|)⁻¹)
      fun y _ ↦ ?_).trans_eq
      (by rw [sub_neg_eq_add, zero_add, abs_of_pos hα0, div_eq_mul_inv, mul_comm])
    have hre : M - |ζ_star.re| ≤ ‖(sgn * M : ℂ) + (y : ℂ) * Complex.I - ζ_star‖ := by
      have hM_nn : 0 ≤ M := (abs_nonneg _).trans hM.le
      have h1 : M - |ζ_star.re| ≤ |sgn * M - ζ_star.re| := by
        calc M - |ζ_star.re| = |sgn * M| - |ζ_star.re| := by
              rw [abs_mul, hsgn, one_mul, abs_of_nonneg hM_nn]
          _ ≤ |sgn * M - ζ_star.re| := abs_sub_abs_le_abs_sub _ _
      exact h1.trans ((by simp [Complex.add_re, Complex.mul_re] :
        ((sgn * M : ℂ) + (y : ℂ) * Complex.I - ζ_star).re = sgn * M - ζ_star.re) ▸
          Complex.abs_re_le_norm _)
    rw [norm_inv]; exact inv_anti₀ hM0 hre
  have hv1 : Tendsto (fun M : ℝ ↦
      Complex.I • ∫ y in (-α)..0, ((M : ℂ) + (y : ℂ) * Complex.I - ζ_star)⁻¹) atTop (𝓝 0) := by
    simpa using hvert 1 (by norm_num)
  have hv2 : Tendsto (fun M : ℝ ↦
      Complex.I • ∫ y in (-α)..0, ((-M : ℂ) + (y : ℂ) * Complex.I - ζ_star)⁻¹) atTop (𝓝 0) := by
    simpa using hvert (-1) (by norm_num)
  convert (hbot.sub htop).add (hv1.sub hv2) using 2; ring

private lemma kappa_inv_qpow_pole_eq {q : ℝ} (hq0 : 0 < q) {κ : ℂ → ℂ}
    (hκ_inv : ∀ {t : ℂ}, t ∈ Complex.slitPlane → κ t⁻¹ = t * κ t)
    (hκ_qpow : ∀ (n : ℤ) {t : ℂ}, t ≠ 0 →
      κ ((q : ℂ) ^ n * t) = t ^ n * (q : ℂ) ^ (n * (n - 1) / 2) * κ t)
    {w₀ : ℂ} (hw_lo : -Real.pi < w₀.im) (hw_hi : w₀.im < 0) :
    κ (Complex.exp (-w₀ - Real.pi * Complex.I) / (q : ℂ)) =
      κ (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2) := by
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_sc hq0
  let u : ℂ := Complex.exp (w₀ + Real.pi * Complex.I)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hu_slit : u ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt (abs_lt.mpr
      ⟨by simp [Complex.add_im]; linarith, by simp [Complex.add_im]; linarith⟩))
  have hqu_slit : (q : ℂ) * u ∈ Complex.slitPlane := by
    rcases hu_slit with h | h
    · left; simpa using mul_pos hq0 h
    · right; simpa [hq0.ne'] using h
  have harg : Complex.exp (-w₀ - Real.pi * Complex.I) / (q : ℂ) = ((q : ℂ) * u)⁻¹ := by
    dsimp [u]; rw [mul_inv, ← Complex.exp_neg]; ring_nf
  have hq2u : (q : ℂ) * u = (q : ℂ) ^ (-1 : ℤ) * (u * (q : ℂ) ^ 2) := by
    rw [zpow_neg_one]; field_simp [hq_ne]
  have hq2_ne : u * (q : ℂ) ^ 2 ≠ 0 := mul_ne_zero hu_ne (pow_ne_zero 2 hq_ne)
  rw [harg, hκ_inv hqu_slit, hq2u, hκ_qpow (-1) hq2_ne]
  have hexp1 : ((-1 : ℤ) * ((-1 : ℤ) - 1) / 2 : ℤ) = 1 := by norm_num
  rw [hexp1, zpow_neg_one, zpow_one, zpow_neg_one]
  field_simp [hq_ne, hu_ne]; ring

private lemma tendsto_sub_one_sub_exp_div_sq :
    Tendsto (fun u : ℂ ↦ (1 - Complex.exp u + u) / u ^ 2) (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 1 (ε / 2), lt_min zero_lt_one (half_pos hε), fun u hnu hu ↦ ?_⟩
  rw [dist_zero_right] at hu
  have hu1 : ‖u‖ ≤ 1 := (hu.trans_le (min_le_left _ _)).le
  have hu_lt : ‖u‖ < ε / 2 := hu.trans_le (min_le_right _ _)
  have hbd := Complex.exp_bound hu1 (n := 3) (by positivity)
  have hsum3 : (∑ m ∈ Finset.range 3, u ^ m / m.factorial) = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum3] at hbd
  have hbd' : ‖Complex.exp u - (1 + u + u ^ 2 / 2)‖ ≤ ‖u‖ ^ 3 :=
    hbd.trans (mul_le_of_le_one_right (pow_nonneg (norm_nonneg u) 3) (by norm_num [Nat.factorial]))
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
    _ < ε / 2 := hu_lt
    _ < ε := half_lt_self hε

private lemma continuousAt_G_sub_pole {h : ℂ → ℂ} {ζ_star : ℂ} (hh : DifferentiableAt ℂ h ζ_star) :
    Tendsto (fun ζ : ℂ ↦ h ζ / (1 - Complex.exp (ζ - ζ_star)) + h ζ_star / (ζ - ζ_star))
      (𝓝[≠] ζ_star) (𝓝 (-deriv h ζ_star + h ζ_star / 2)) := by
  have ht_sub : Tendsto (fun ζ : ℂ ↦ ζ - ζ_star) (𝓝[≠] ζ_star) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have ht0 : Tendsto (fun ζ : ℂ ↦ ζ - ζ_star) (𝓝 ζ_star) (𝓝 (ζ_star - ζ_star)) :=
        (continuousAt_id.sub continuousAt_const).tendsto
      rw [sub_self] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun ζ hζ ↦ sub_ne_zero.mpr (mem_compl_singleton_iff.mp hζ)⟩
  have hslope : Tendsto (fun u : ℂ ↦ (Complex.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) := by
    have hd := (Complex.hasDerivAt_exp 0).tendsto_slope_zero
    simpa [slope, Complex.exp_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using hd
  have hinv_exp : Tendsto (fun u : ℂ ↦ u / (1 - Complex.exp u)) (𝓝[≠] 0) (𝓝 (-1)) := by
    have heq : ∀ᶠ u in 𝓝[≠] (0 : ℂ), -((Complex.exp u - 1) / u)⁻¹ = u / (1 - Complex.exp u) := by
      refine eventually_nhdsWithin_of_forall fun u _ ↦ ?_
      rw [inv_div, ← div_neg, neg_sub]
    refine Tendsto.congr' heq ?_
    simpa using (hslope.inv₀ one_ne_zero).neg
  have h1 : Tendsto (fun ζ : ℂ ↦ (h ζ - h ζ_star) / (ζ - ζ_star) *
        ((ζ - ζ_star) / (1 - Complex.exp (ζ - ζ_star))))
      (𝓝[≠] ζ_star) (𝓝 (deriv h ζ_star * (-1))) :=
    (hh.hasDerivAt.tendsto_slope_zero.comp (show Tendsto (fun ζ : ℂ ↦ ζ - ζ_star) (𝓝[≠] ζ_star)
      (𝓝[≠] 0) from ht_sub) |>.congr' (eventually_nhdsWithin_of_forall fun ζ _ ↦ by
        simp [smul_eq_mul, div_eq_mul_inv, mul_comm])).mul (hinv_exp.comp ht_sub)
  have h2 : Tendsto (fun ζ : ℂ ↦ h ζ_star *
        (((1 - Complex.exp (ζ - ζ_star) + (ζ - ζ_star)) / (ζ - ζ_star) ^ 2) *
          ((ζ - ζ_star) / (1 - Complex.exp (ζ - ζ_star)))))
      (𝓝[≠] ζ_star) (𝓝 (h ζ_star * ((-1 / 2) * (-1)))) :=
    tendsto_const_nhds.mul ((tendsto_sub_one_sub_exp_div_sq.comp ht_sub).mul
      (hinv_exp.comp ht_sub))
  have heq : ∀ᶠ ζ in 𝓝[≠] ζ_star,
      (h ζ - h ζ_star) / (ζ - ζ_star) * ((ζ - ζ_star) / (1 - Complex.exp (ζ - ζ_star))) +
        h ζ_star * (((1 - Complex.exp (ζ - ζ_star) + (ζ - ζ_star)) / (ζ - ζ_star) ^ 2) *
          ((ζ - ζ_star) / (1 - Complex.exp (ζ - ζ_star)))) =
      h ζ / (1 - Complex.exp (ζ - ζ_star)) + h ζ_star / (ζ - ζ_star) := by
    filter_upwards [eventually_nhdsWithin_of_forall fun ζ hζ ↦
      sub_ne_zero.mpr (mem_compl_singleton_iff.mp hζ),
      ht_sub.eventually_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos))] with ζ hζ0 hζ1
    have hexp_ne : 1 - Complex.exp (ζ - ζ_star) ≠ 0 := fun h0 ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h0).symm
      have hnorm : ‖ζ - ζ_star‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ1
      have hk0 : k = 0 := by
        by_contra hkn
        have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
        have h2pi : 2 * Real.pi ≤ ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
          nlinarith [Real.two_le_pi]
        rw [← hk] at h2pi; linarith [Real.two_le_pi]
      rw [hk0, Int.cast_zero, zero_mul] at hk; exact hζ0 hk
    field_simp [hζ0, hexp_ne]; ring
  convert (h1.add h2).congr' heq using 2; ring

private lemma vHyperRot_sub_vHyper_of_kappa {q α : ℝ} (hq0 : 0 < q) (hα : α < Real.pi)
    {κ : ℂ → ℂ} (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (hκ_bd : ∀ {θ : ℝ}, 0 < θ → θ < Real.pi → ∀ k : ℤ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ, ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (hκ_inv : ∀ {t : ℂ}, t ∈ Complex.slitPlane → κ t⁻¹ = t * κ t)
    (hκ_qpow : ∀ (n : ℤ) {t : ℂ}, t ≠ 0 →
      κ ((q : ℂ) ^ n * t) = t ^ n * (q : ℂ) ^ (n * (n - 1) / 2) * κ t)
    (n : ℕ) {w₀ : ℂ} (hw_lo : -Real.pi < w₀.im) (hw_hi : w₀.im < 0)
    (hα_lo : Real.pi + w₀.im < α) :
    (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) *
          Complex.exp ((n : ℂ) * (w₀ + 2 * Real.pi * Complex.I)) *
          (∫ s in Set.Ioi (0 : ℝ),
            ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) ^ ((n : ℤ) - 1) *
              κ ((s : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) /
              (1 + (s : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (q : ℂ) *
                Complex.exp (w₀ + 2 * Real.pi * Complex.I)) *
              Complex.exp (-Complex.I * (α : ℂ))) -
        (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
          (∫ t in Set.Ioi (0 : ℝ),
            (t : ℂ) ^ ((n : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * Complex.exp w₀)) /
              (1 + (t : ℂ))) =
      2 * Real.pi * Complex.I * (-1 : ℂ) ^ ((n : ℤ) - 1) *
        (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        κ (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2) := by
  have hα0 : 0 < α := by linarith
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_sc hq0
  have hzw_slit : Complex.exp w₀ ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt (abs_lt.mpr
      ⟨hw_lo, by linarith [Real.pi_pos]⟩))
  have hexp_per : Complex.exp (w₀ + 2 * Real.pi * Complex.I) = Complex.exp w₀ := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexp_nper : Complex.exp ((n : ℂ) * (w₀ + 2 * Real.pi * Complex.I)) =
      Complex.exp ((n : ℂ) * w₀) := by
    rw [mul_add, Complex.exp_add,
      show (n : ℂ) * (2 * Real.pi * Complex.I) = ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; rfl,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [zpow_mul_kappa_div_one_add_eq hq0 hκ_diff hκ_bd n hzw_slit,
    show (Complex.exp w₀) ^ n = Complex.exp ((n : ℂ) * w₀) from (Complex.exp_nat_mul w₀ n).symm,
    hexp_per, hexp_nper, integral_ray_eq_integral_real n w₀, integral_Ioi_eq_integral_real n w₀,
    ← mul_sub]
  let ζ_star : ℂ := -w₀ - (Real.log q : ℂ) - Real.pi * Complex.I
  have hζ_im : ζ_star.im = -(w₀.im + Real.pi) := by
    dsimp [ζ_star]; simp; ring
  have hζ_lo : -α < ζ_star.im := by rw [hζ_im]; linarith
  have hζ_hi : ζ_star.im < 0 := by rw [hζ_im]; linarith
  let h : ℂ → ℂ := fun ζ ↦ Complex.exp ((n : ℂ) * ζ) * κ (Complex.exp ζ)
  let G : ℂ → ℂ := fun ζ ↦ h ζ / (1 + (q : ℂ) * Complex.exp (w₀ + ζ))
  have hden_eq : ∀ ζ : ℂ, 1 + (q : ℂ) * Complex.exp (w₀ + ζ) = 1 - Complex.exp (ζ - ζ_star) := by
    intro ζ
    have hq_exp : (q : ℂ) = Complex.exp (Real.log q : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hq0]
    have hmul : (q : ℂ) * Complex.exp (w₀ + ζ) = -Complex.exp (ζ - ζ_star) := by
      have hexp_split : Complex.exp (ζ - ζ_star) =
          Complex.exp (Real.pi * Complex.I) * Complex.exp (Real.log q : ℂ) *
            Complex.exp (w₀ + ζ) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; dsimp [ζ_star]; ring
      rw [hexp_split, Complex.exp_pi_mul_I, ← hq_exp]; ring
    rw [hmul]; ring
  have hden_ne_strip : ∀ ζ : ℂ, ζ.im ∈ Set.Icc (-α) 0 → ζ ≠ ζ_star →
      1 + (q : ℂ) * Complex.exp (w₀ + ζ) ≠ 0 := by
    intro ζ hζ_im hne h0
    rw [hden_eq, sub_eq_zero, eq_comm, Complex.exp_eq_one_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have him : ζ.im - ζ_star.im = (k : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simpa [Complex.sub_im, Complex.mul_im] using this
    have hbd_im : -(2 * Real.pi) < ζ.im - ζ_star.im ∧ ζ.im - ζ_star.im < 2 * Real.pi := by
      constructor <;> linarith [hζ_lo, hζ_hi, hζ_im.1, hζ_im.2, Real.pi_pos]
    have hk0 : k = 0 := by
      have h1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < (1 : ℤ) := by exact_mod_cast h2
      omega
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact hne hk
  have hh_diff : DifferentiableOn ℂ h {ζ : ℂ | |ζ.im| < Real.pi} := fun ζ hζ ↦ by
    have hζ_slit : Complex.exp ζ ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt hζ)
    exact (((differentiableAt_fun_id.const_mul (n : ℂ)).cexp).mul
      ((hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hζ_slit)).comp ζ
        Complex.differentiableAt_exp)).differentiableWithinAt
  have hζ_star_in : ζ_star ∈ {ζ : ℂ | |ζ.im| < Real.pi} :=
    show |ζ_star.im| < Real.pi from
      abs_lt.mpr ⟨by linarith [hζ_lo, hα], by linarith [hζ_hi, Real.pi_pos]⟩
  have hh_at_star : DifferentiableAt ℂ h ζ_star := hh_diff.differentiableAt
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const |>.mem_nhds hζ_star_in)
  let R_star : ℂ := -h ζ_star
  let val_star : ℂ := -deriv h ζ_star + h ζ_star / 2
  let Gtilde : ℂ → ℂ := fun ζ ↦ if ζ = ζ_star then val_star else G ζ - R_star / (ζ - ζ_star)
  have hG_diff_pt : ∀ ζ : ℂ, ζ.im ∈ Set.Icc (-α) 0 → ζ ≠ ζ_star → DifferentiableAt ℂ G ζ :=
    fun ζ hζ_im hstar ↦ by
      have hstrip : ζ ∈ {z : ℂ | |z.im| < Real.pi} :=
        abs_le.mpr ⟨by linarith [hζ_im.1], by linarith [hζ_im.2]⟩ |>.trans_lt hα
      have hd_h : DifferentiableAt ℂ h ζ := hh_diff.differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hstrip)
      exact hd_h.div
        (((differentiableAt_fun_id.const_add w₀).cexp).const_mul (q : ℂ) |>.const_add 1)
        (hden_ne_strip ζ hζ_im hstar)
  have hGtilde_diff_pt : ∀ ζ : ℂ, ζ.im ∈ Set.Icc (-α) 0 → ζ ≠ ζ_star →
      DifferentiableAt ℂ Gtilde ζ := fun ζ hζ_im hstar ↦ by
    have hd_pole : DifferentiableAt ℂ (fun z ↦ R_star / (z - ζ_star)) ζ :=
      (differentiableAt_const _).div (differentiableAt_fun_id.sub_const _) (sub_ne_zero.mpr hstar)
    have heq_nhds : ∀ᶠ z in 𝓝 ζ, Gtilde z = G z - R_star / (z - ζ_star) :=
      Eventually.mono (isOpen_compl_singleton.mem_nhds hstar) fun z hz ↦ by
        simp [Gtilde, mem_compl_singleton_iff.mp hz]
    exact ((hG_diff_pt ζ hζ_im hstar).sub hd_pole).congr_of_eventuallyEq heq_nhds
  have hGtilde_rect : ∀ M : ℝ, |ζ_star.re| < M →
      ((∫ x : ℝ in (-M)..M, Gtilde ((x : ℂ) + (-α : ℝ) * Complex.I)) -
          (∫ x : ℝ in (-M)..M, Gtilde ((x : ℂ) + (0 : ℝ) * Complex.I))) +
        (Complex.I • (∫ y : ℝ in (-α)..0, Gtilde ((M : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ in (-α)..0, Gtilde ((-M : ℂ) + (y : ℂ) * Complex.I))) = 0 := by
    intro M hM
    have hcont : ContinuousOn Gtilde (Set.uIcc (-M) M ×ℂ Set.uIcc (-α) 0) := fun ζ hζ ↦ by
      by_cases hstar : ζ = ζ_star
      · subst hstar
        have ht : Tendsto Gtilde (𝓝[≠] ζ_star) (𝓝 (Gtilde ζ_star)) := by
          have ht0 := continuousAt_G_sub_pole hh_at_star
          rw [show Gtilde ζ_star = -deriv h ζ_star + h ζ_star / 2 by simp [Gtilde, val_star]]
          refine ht0.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
          simp [Gtilde, G, R_star, mem_compl_singleton_iff.mp hz, hden_eq, neg_div, sub_neg_eq_add]
        have hca : ContinuousAt Gtilde ζ_star := by
          rw [Metric.continuousAt_iff]; intro ε hε
          obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht ε hε
          refine ⟨δ, hδ0, fun {z} hz ↦ ?_⟩
          rcases eq_or_ne z ζ_star with rfl | hne
          · simpa using hε
          · exact hδ hne hz
        exact hca.continuousWithinAt
      · have h2 := hζ.2; rw [Set.uIcc_of_le (by linarith)] at h2
        exact (hGtilde_diff_pt ζ h2 hstar).continuousAt.continuousWithinAt
    have hdiff : ∀ ζ ∈ (Ioo (min (-M) M) (max (-M) M) ×ℂ Ioo (min (-α) 0) (max (-α) 0)) \
        ({ζ_star} : Set ℂ), DifferentiableAt ℂ Gtilde ζ := fun ζ hζ ↦ by
      have h2 := hζ.1.2; rw [min_eq_left (by linarith), max_eq_right (by linarith)] at h2
      exact hGtilde_diff_pt ζ ⟨h2.1.le, h2.2.le⟩ fun h0 ↦ hζ.2 (Set.mem_singleton_iff.mpr h0)
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable Gtilde
      ((-M : ℂ) + (-α : ℝ) * Complex.I) ((M : ℂ) + (0 : ℝ) * Complex.I) {ζ_star}
      (countable_singleton ζ_star) (by
        simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hcont)
      (by
        simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hdiff)
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, add_sub_assoc] using hc
  have hGtilde_split : ∀ M : ℝ, |ζ_star.re| < M →
      (((∫ x in (-M)..M, G ((x : ℂ) + (-α : ℝ) * Complex.I)) -
          (∫ x in (-M)..M, G ((x : ℂ) + (0 : ℝ) * Complex.I))) +
        (Complex.I • (∫ y in (-α)..0, G ((M : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y in (-α)..0, G ((-M : ℂ) + (y : ℂ) * Complex.I)))) -
      R_star * (((∫ x in (-M)..M, ((x : ℂ) + (-α : ℝ) * Complex.I - ζ_star)⁻¹) -
          (∫ x in (-M)..M, ((x : ℂ) + (0 : ℝ) * Complex.I - ζ_star)⁻¹)) +
        (Complex.I • (∫ y in (-α)..0, ((M : ℂ) + (y : ℂ) * Complex.I - ζ_star)⁻¹) -
          Complex.I • (∫ y in (-α)..0, ((-M : ℂ) + (y : ℂ) * Complex.I - ζ_star)⁻¹))) = 0 := by
    intro M hM
    have hint_side : ∀ (z₀ : ℝ → ℂ) (a b : ℝ), ContinuousOn z₀ (Set.uIcc a b) →
        (∀ t ∈ Set.uIcc a b, z₀ t ≠ ζ_star) →
        (∀ t ∈ Set.uIcc a b, (z₀ t).im ∈ Set.Icc (-α) 0) →
        (∫ t in a..b, Gtilde (z₀ t)) =
          (∫ t in a..b, G (z₀ t)) - R_star * ∫ t in a..b, (z₀ t - ζ_star)⁻¹ := by
      intro z₀ a b hz₀ hne him_cc
      have hcg : ContinuousOn (fun t ↦ G (z₀ t)) (Set.uIcc a b) := fun t ht ↦
        (hG_diff_pt (z₀ t) (him_cc t ht) (hne t ht)).continuousAt.comp_continuousWithinAt
          (hz₀ t ht)
      have hcp : ContinuousOn (fun t ↦ R_star / (z₀ t - ζ_star)) (Set.uIcc a b) :=
        continuousOn_const.div (hz₀.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr (hne t ht)
      have hcongr : ∫ t in a..b, Gtilde (z₀ t) =
          ∫ t in a..b, G (z₀ t) - R_star / (z₀ t - ζ_star) :=
        intervalIntegral.integral_congr fun t ht ↦ by simp [Gtilde, hne t ht]
      rw [hcongr, intervalIntegral.integral_sub hcg.intervalIntegrable hcp.intervalIntegrable]
      congr 1; simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    have hu_α : Set.uIcc (-α) 0 = Set.Icc (-α) 0 := Set.uIcc_of_le (by linarith)
    have h1 := hint_side (fun x : ℝ ↦ (x : ℂ) + (-α : ℝ) * Complex.I) (-M) M
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x _ h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith [hζ_lo])
      (fun _ _ ↦ by simp [hα0.le])
    have h2 := hint_side (fun x : ℝ ↦ (x : ℂ) + (0 : ℝ) * Complex.I) (-M) M
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x _ h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith [hζ_hi])
      (fun _ _ ↦ by simp [hα0.le])
    have h3 := hint_side (fun y : ℝ ↦ (M : ℂ) + (y : ℂ) * Complex.I) (-α) 0
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y _ h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith [le_abs_self ζ_star.re])
      (fun y hy ↦ by simpa [hu_α] using hy)
    have h4 := hint_side (fun y : ℝ ↦ (-M : ℂ) + (y : ℂ) * Complex.I) (-α) 0
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y _ h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith [neg_le_abs ζ_star.re])
      (fun y hy ↦ by simpa [hu_α] using hy)
    rw [← hGtilde_rect M hM, h1, h2, h3, h4]; simp only [smul_eq_mul]; ring
  have hint_bot : Integrable (fun x : ℝ ↦ G ((x : ℂ) + (-α : ℝ) * Complex.I)) := by
    have heq : (fun x : ℝ ↦ G ((x : ℂ) + (-α : ℝ) * Complex.I)) = fun x : ℝ ↦
        Complex.exp ((n : ℂ) * ((x : ℂ) + (-α : ℝ) * Complex.I)) *
          κ (Complex.exp ((x : ℂ) + (-α : ℝ) * Complex.I)) /
          (1 + (q : ℂ) * Complex.exp ((w₀ + 2 * Real.pi * Complex.I) +
            ((x : ℂ) + (-α : ℝ) * Complex.I))) := by
      ext x; dsimp [G, h]
      rw [show (w₀ + 2 * Real.pi * Complex.I) + ((x : ℂ) + (-α : ℝ) * Complex.I) =
        (w₀ + ((x : ℂ) + (-α : ℝ) * Complex.I)) + 2 * Real.pi * Complex.I by ring,
        Complex.exp_add (w₀ + ((x : ℂ) + (-α : ℝ) * Complex.I)),
        Complex.exp_two_pi_mul_I, mul_one]
    rw [heq]
    set θ_b : ℝ := Real.pi - (α - (w₀.im + Real.pi)) / 2
    have hθ_b : θ_b < Real.pi := by dsimp [θ_b]; linarith
    have hwy : |((w₀ + 2 * Real.pi * Complex.I).im + (-α))| ≤ θ_b := by
      have him_eq : (w₀ + 2 * Real.pi * Complex.I).im + (-α) = w₀.im + 2 * Real.pi - α := by
        simp [Complex.add_im, Complex.mul_im]; ring
      rw [him_eq, abs_of_pos (by linarith)]; dsimp [θ_b]; linarith [Real.pi_pos]
    have hα_abs : |α| < Real.pi := abs_lt.mpr ⟨by linarith [Real.pi_pos], hα⟩
    exact integrable_G_line hq0 hα_abs hθ_b hκ_diff hκ_bd n (w₀ + 2 * Real.pi * Complex.I) (-α)
      (by rw [abs_neg]) hwy
  have hα_abs : |α| < Real.pi := abs_lt.mpr ⟨by linarith [Real.pi_pos], hα⟩
  have hint_top : Integrable (fun x : ℝ ↦ G ((x : ℂ) + (0 : ℝ) * Complex.I)) :=
    integrable_G_line hq0 hα_abs (abs_lt.mpr ⟨hw_lo, by linarith [Real.pi_pos]⟩) hκ_diff hκ_bd n
      w₀ 0 (by simp [abs_nonneg α]) (by simp)
  have hbot_lim : Tendsto (fun M : ℝ ↦ ∫ x in (-M)..M, G ((x : ℂ) + (-α : ℝ) * Complex.I))
      atTop (𝓝 (∫ x : ℝ, G ((x : ℂ) + (-α : ℝ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint_bot tendsto_neg_atTop_atBot tendsto_id
  have htop_lim : Tendsto (fun M : ℝ ↦ ∫ x in (-M)..M, G ((x : ℂ) + (0 : ℝ) * Complex.I))
      atTop (𝓝 (∫ x : ℝ, G ((x : ℂ) + (0 : ℝ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint_top tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨C₀, hC₀, hbd⟩ := norm_exp_mul_kappa_le hα_abs hκ_bd n
  let M₀ : ℝ := max (|ζ_star.re| + 1) (max (Real.log (2 / q) - w₀.re) (Real.log (2 * q) + w₀.re))
  have hvert_bound : ∀ sgn : ℝ, |sgn| = 1 → (∀ M : ℝ, M₀ ≤ M → ∀ y ∈ Set.Icc (-α) 0,
      (1 / 2 : ℝ) ≤ ‖1 + (q : ℂ) * Complex.exp (w₀ + ((sgn * M : ℂ) + (y : ℂ) * Complex.I))‖) →
      Tendsto (fun M : ℝ ↦ Complex.I • ∫ y in (-α)..0, G ((sgn * M : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := fun sgn hsgn hden ↦ by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      (by simpa using
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (α * (2 * C₀)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop M₀] with M hM
    rw [norm_smul, Complex.norm_I, one_mul]
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans
      (by have h1 : |ζ_star.re| + 1 ≤ M := (le_max_left _ _).trans hM; linarith)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * C₀ * Real.exp (-M))
      fun y hy ↦ ?_).trans_eq (by rw [sub_neg_eq_add, zero_add, abs_of_pos hα0]; ring)
    have hy_mem : y ∈ Set.Icc (-α) 0 := by
      rw [Set.uIoc_of_le (by linarith)] at hy; exact ⟨hy.1.le, hy.2⟩
    have him_le : |((sgn * M : ℂ) + (y : ℂ) * Complex.I).im| ≤ |α| := by
      simpa [Complex.add_im, Complex.mul_im, abs_of_pos hα0] using
        abs_le.mpr ⟨hy_mem.1, by linarith [hy_mem.2]⟩
    have hre_abs : |((sgn * M : ℂ) + (y : ℂ) * Complex.I).re| = M := by
      simp [Complex.add_re, Complex.mul_re, abs_mul, hsgn, abs_of_nonneg hM_nn]
    have hbd' : ‖Complex.exp ((n : ℂ) * ((sgn * M : ℂ) + (y : ℂ) * Complex.I)) *
          κ (Complex.exp ((sgn * M : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C₀ * Real.exp (-M) := by
      have h0 := hbd _ him_le; rwa [hre_abs] at h0
    dsimp [G, h]; rw [norm_div]
    exact (div_le_div₀ (by positivity) hbd' (by norm_num) (hden M hM y hy_mem)).trans_eq (by ring)
  have hvert_right : Tendsto (fun M : ℝ ↦
      Complex.I • ∫ y in (-α)..0, G ((M : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using hvert_bound 1 (by norm_num) fun M hM y _ ↦ by
      have hM_re : Real.log (2 / q) ≤ w₀.re + M := by
        have h1 : Real.log (2 / q) - w₀.re ≤ M :=
          (le_max_left _ _).trans ((le_max_right (|ζ_star.re| + 1) _).trans hM)
        linarith
      have hnorm2 : 2 ≤
          ‖(q : ℂ) * Complex.exp (w₀ + (((1 : ℝ) * M : ℂ) + (y : ℂ) * Complex.I))‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le, Complex.norm_exp,
          show (w₀ + (((1 : ℝ) * M : ℂ) + (y : ℂ) * Complex.I)).re = w₀.re + M by
            simp [Complex.add_re, Complex.mul_re]]
        have hexp2 : 2 / q ≤ Real.exp (w₀.re + M) := by
          calc 2 / q = Real.exp (Real.log (2 / q)) := (Real.exp_log (by positivity)).symm
            _ ≤ Real.exp (w₀.re + M) := Real.exp_le_exp.mpr hM_re
        calc (2 : ℝ) = q * (2 / q) := by field_simp [hq0.ne']
          _ ≤ q * Real.exp (w₀.re + M) := mul_le_mul_of_nonneg_left hexp2 hq0.le
      have htri := norm_sub_norm_le
        ((q : ℂ) * Complex.exp (w₀ + (((1 : ℝ) * M : ℂ) + (y : ℂ) * Complex.I))) (-1)
      rw [sub_neg_eq_add, norm_neg, norm_one] at htri
      linarith [show ‖(q : ℂ) * Complex.exp (w₀ + (((1 : ℝ) * M : ℂ) + (y : ℂ) * Complex.I)) + 1‖ =
        ‖1 + (q : ℂ) * Complex.exp (w₀ + (((1 : ℝ) * M : ℂ) + (y : ℂ) * Complex.I))‖ by
          rw [add_comm]]
  have hvert_left : Tendsto (fun M : ℝ ↦
      Complex.I • ∫ y in (-α)..0, G ((-M : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using hvert_bound (-1) (by norm_num) fun M hM y _ ↦ by
      have hM_re : w₀.re - M ≤ -Real.log (2 * q) := by
        have h1 : Real.log (2 * q) + w₀.re ≤ M :=
          (le_max_right _ _).trans ((le_max_right (|ζ_star.re| + 1) _).trans hM)
        linarith
      have hnorm_half : ‖(q : ℂ) *
          Complex.exp (w₀ + ((((-1 : ℝ) * M : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le, Complex.norm_exp,
          show (w₀ + ((((-1 : ℝ) * M : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = w₀.re - M by
            simp [Complex.add_re, Complex.mul_re, sub_eq_add_neg]]
        have hexp_half : Real.exp (w₀.re - M) ≤ (2 * q)⁻¹ := by
          calc Real.exp (w₀.re - M) ≤ Real.exp (-Real.log (2 * q)) := Real.exp_le_exp.mpr hM_re
            _ = (Real.exp (Real.log (2 * q)))⁻¹ := Real.exp_neg _
            _ = (2 * q)⁻¹ := by rw [Real.exp_log (by positivity)]
        calc q * Real.exp (w₀.re - M) ≤ q * (2 * q)⁻¹ := mul_le_mul_of_nonneg_left hexp_half hq0.le
          _ = 1 / 2 := by field_simp [hq0.ne']
      have htri := norm_sub_norm_le (1 : ℂ)
        (-((q : ℂ) * Complex.exp (w₀ + ((((-1 : ℝ) * M : ℝ) : ℂ) + (y : ℂ) * Complex.I))))
      rw [sub_neg_eq_add, norm_neg, norm_one] at htri
      simpa using show (1 / 2 : ℝ) ≤
          ‖1 + (q : ℂ) * Complex.exp (w₀ + ((((-1 : ℝ) * M : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ by
        linarith
  have hpole_lim := tendsto_rect_inv_sub_pole hα0 ζ_star hζ_lo hζ_hi
  have hlim_all := ((hbot_lim.sub htop_lim).add (hvert_right.sub hvert_left)).sub
    ((tendsto_const_nhds (x := R_star)).mul hpole_lim)
  have hzero : (((∫ x : ℝ, G ((x : ℂ) + (-α : ℝ) * Complex.I)) -
      (∫ x : ℝ, G ((x : ℂ) + (0 : ℝ) * Complex.I))) + (0 - 0)) -
      R_star * (2 * Real.pi * Complex.I) = 0 :=
    tendsto_nhds_unique (hlim_all.congr' (Eventually.mono (eventually_gt_atTop (|ζ_star.re|))
      fun M hM ↦ hGtilde_split M hM)) tendsto_const_nhds
  have hdiff_eq : (∫ x : ℝ, G ((x : ℂ) + (-α : ℝ) * Complex.I)) -
      (∫ x : ℝ, G ((x : ℂ) + (0 : ℝ) * Complex.I)) = R_star * (2 * Real.pi * Complex.I) := by
    rw [sub_zero, add_zero, sub_eq_zero] at hzero; exact hzero
  have hbot_eq : (∫ x : ℝ, Complex.exp ((n : ℂ) * ((x : ℂ) - Complex.I * (α : ℂ))) *
      κ (Complex.exp ((x : ℂ) - Complex.I * (α : ℂ))) /
      (1 + (q : ℂ) * Complex.exp (w₀ + ((x : ℂ) - Complex.I * (α : ℂ))))) =
      ∫ x : ℝ, G ((x : ℂ) + (-α : ℝ) * Complex.I) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp [G, h]
      rw [show (x : ℂ) - Complex.I * (α : ℂ) = (x : ℂ) + (-α : ℝ) * Complex.I by
        push_cast; ring])
  have htop_eq : (∫ x : ℝ, Complex.exp ((n : ℂ) * (x : ℂ)) * κ (Complex.exp (x : ℂ)) /
      (1 + (q : ℂ) * Complex.exp (w₀ + (x : ℂ)))) = ∫ x : ℝ, G ((x : ℂ) + (0 : ℝ) * Complex.I) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by simp [G, h])
  rw [hbot_eq, htop_eq, hdiff_eq]
  have hexp_star : Complex.exp ζ_star = Complex.exp (-w₀ - Real.pi * Complex.I) / (q : ℂ) := by
    dsimp [ζ_star]
    rw [show -w₀ - (Real.log q : ℂ) - Real.pi * Complex.I =
      (-w₀ - Real.pi * Complex.I) + (-(Real.log q : ℂ)) by ring, Complex.exp_add,
      Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hq0, div_eq_mul_inv]
  have hexp_nw : Complex.exp ((n : ℂ) * w₀) * Complex.exp ((n : ℂ) * ζ_star) =
      (-1 : ℂ) ^ (n : ℤ) * (q : ℂ) ^ (-(n : ℤ)) := by
    have hwζ : (n : ℂ) * (w₀ + ζ_star) =
        -((n : ℕ) : ℂ) * (Real.log q : ℂ) - (n : ℕ) * (Real.pi * Complex.I) := by
      dsimp [ζ_star]; ring
    rw [← Complex.exp_add, ← mul_add, hwζ, Complex.exp_sub, neg_mul, Complex.exp_neg,
      Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hq0, Complex.exp_nat_mul,
      Complex.exp_pi_mul_I, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
    have hinv : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk; simp [← two_mul, pow_mul]
      · subst hk; simp [pow_add, pow_mul]
    rw [hinv, zpow_natCast]; ring
  have hneg1_exp : -(-1 : ℂ) ^ (n : ℤ) = (-1 : ℂ) ^ ((n : ℤ) - 1) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; ring
  have hq_exp : (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * (q : ℂ) ^ (-(n : ℤ)) =
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) := by
    rw [← zpow_add₀ hq_ne]; congr 1
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self (n : ℤ)
    rw [show (n : ℤ) * ((n : ℤ) - 3) = 2 * (k - (n : ℤ)) by linarith,
      Int.mul_ediv_cancel_left _ two_ne_zero,
      show (n : ℤ) * ((n : ℤ) - 5) = 2 * (k - 2 * (n : ℤ)) by linarith,
      Int.mul_ediv_cancel_left _ two_ne_zero]; omega
  dsimp [R_star, h]
  rw [hexp_star, kappa_inv_qpow_pole_eq hq0 hκ_inv hκ_qpow hw_lo hw_hi]
  calc (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * Complex.exp ((n : ℂ) * w₀) *
        (-(Complex.exp ((n : ℂ) * ζ_star) *
            κ (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2)) *
          (2 * Real.pi * Complex.I))
      = 2 * Real.pi * Complex.I *
          (-(Complex.exp ((n : ℂ) * w₀) * Complex.exp ((n : ℂ) * ζ_star))) *
          (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) *
          κ (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2) := by ring
    _ = 2 * Real.pi * Complex.I * (-(-1 : ℂ) ^ (n : ℤ)) *
          ((q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * (q : ℂ) ^ (-(n : ℤ))) *
          κ (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2) := by rw [hexp_nw]; ring
    _ = _ := by rw [hneg1_exp, hq_exp]

/-- Stokes jump formula `\eqref{573}` for `vHyperRotE`:
for $0 < q < 1$, $-\pi < \mathrm{Im}(w_0) < 0$, and $\pi + \mathrm{Im}(w_0) < \alpha < \pi$,
$$v_{n,E}^{(\alpha)}(w_0 + 2\pi i) - v_{n,E}(e^{w_0})
  = 2\pi i (-1)^{n-1} q^{\frac{n(n-5)}{2}} \kappa_E(e^{w_0 + \pi i} q^2).$$ -/
theorem vHyperRotE_sub_vHyperE {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα : α < Real.pi)
    (n : ℕ) {w₀ : ℂ} (hw_lo : -Real.pi < w₀.im) (hw_hi : w₀.im < 0)
    (hα_lo : Real.pi + w₀.im < α) :
    vHyperRotE q n α (w₀ + 2 * Real.pi * Complex.I) - vHyperE q n (Complex.exp w₀) =
      2 * Real.pi * Complex.I * (-1 : ℂ) ^ ((n : ℤ) - 1) *
        (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        kappaE q (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2) := by
  rw [vHyperRotE_def, vHyperE_def]
  exact vHyperRot_sub_vHyper_of_kappa hq0 hα (differentiableOn_kappaE_slitPlane hq0 hq1)
    (fun hθ0 hθ k ↦ kappaE_superpoly_bound hq0 hq1 hθ0.le hθ k)
    (fun {t} ht ↦ by
      rw [kappaE_def, kappaE_def, qExpKernel_inv hq0 hq1.ne ht]; ring)
    (fun m {t} ht ↦ kappaE_qpow_mul hq0 hq1 m ht) n hw_lo hw_hi hα_lo

/-- Stokes jump formula `\eqref{573}` for `vHyperRotTheta`:
for $0 < q < 1$, $-\pi < \mathrm{Im}(w_0) < 0$, and $\pi + \mathrm{Im}(w_0) < \alpha < \pi$,
$$v_{n,\theta}^{(\alpha)}(w_0 + 2\pi i) - v_{n,\theta}(e^{w_0})
  = 2\pi i (-1)^{n-1} q^{\frac{n(n-5)}{2}} \kappa_\theta(e^{w_0 + \pi i} q^2).$$ -/
theorem vHyperRotTheta_sub_vHyperTheta {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα : α < Real.pi)
    (n : ℕ) {w₀ : ℂ} (hw_lo : -Real.pi < w₀.im) (hw_hi : w₀.im < 0)
    (hα_lo : Real.pi + w₀.im < α) :
    vHyperRotTheta q n α (w₀ + 2 * Real.pi * Complex.I) - vHyperTheta q n (Complex.exp w₀) =
      2 * Real.pi * Complex.I * (-1 : ℂ) ^ ((n : ℤ) - 1) *
        (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        kappaTheta q (Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2) := by
  rw [vHyperRotTheta_def, vHyperTheta_def]
  exact vHyperRot_sub_vHyper_of_kappa hq0 hα (differentiableOn_kappaTheta_slitPlane hq0 hq1)
    (fun hθ0 hθ k ↦ kappaTheta_superpoly_bound hq0 hq1 hθ0 hθ k)
    (fun {t} ht ↦ kappaTheta_inv hq0 hq1 (Complex.slitPlane_ne_zero ht))
    (fun m {t} ht ↦ kappaTheta_qpow_mul hq0 hq1 m ht) n hw_lo hw_hi hα_lo

end StokesConnection

end Papers.arxiv_2611_12688
