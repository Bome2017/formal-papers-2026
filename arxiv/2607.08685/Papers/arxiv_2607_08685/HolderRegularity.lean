module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunyi (Mark) Ma, "A Short Proof of Optimal
   Regularity for minimizers of the Alt-Phillips Problem", arXiv:2607.08685,
   https://arxiv.org/abs/2607.08685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FreeBoundary.CampanatoPerturbation
public import PaperLib.Analysis.FreeBoundary.Rescaling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Basic
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder

/-!
# Interior Hölder Regularity for Perturbed Dirichlet Minimizers

Formalizes Section 2 of `main.tex` (`arXiv:2607.08685`) under
standard Lean axioms, establishing preliminary interior $C^{0,\alpha}$ Hölder regularity for
local minimizers of small perturbations of the Dirichlet energy with quadratic potential growth
and its application to minimizers of the Alt--Phillips functional $\mathcal{J}^\gamma$.

## Main declarations

All public declarations are in the `Papers.arxiv_2607_08685` namespace:

* `holder_lemma`: one-step Campanato oscillation decay with dimension-dependent amplitude bound
  $M(d) \ge 1$, decay scale $\rho(d, \alpha) \in (0, 1/2)$, and coupling threshold
  $\delta_1(d, \alpha, \Lambda) \in (0, 1)$.
* `holder_proposition`, `holder_proposition_norm`: interior $C^{0,\alpha}(\overline{B_{1/2}})$
  and $L^\infty(\overline{B_{1/2}})$ estimates for small quadratic perturbations of the Dirichlet
  energy.
* `holder_cor_lambda`, `holder_cor`, `holder_cor_closedBall`, `holder_cor_norm`: interior
  $C^{0,\alpha}_{\mathrm{loc}}(B_1)$ continuity and quantitative $\overline{B_{1/2}}$ bounds for
  minimizers of the Alt--Phillips energy with parameter $\lambda \in [0, 1]$ and $\lambda = 1$.

## Source correspondence

Corresponds to Section 2 (`Hölder Regularity`) of `main.tex`
(`arXiv:2607.08685`).

-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.MeasureTheory TauCeti.PDE PDE
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2607_08685

/-! ### Private helpers for the one-step Campanato lemma -/

section OneStepHelpers

private lemma memLp_value_unitBall {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) :
    MemLp (W1p.value u) 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  simpa only [coe_unitBallOpens] using Lp.memLp (W1p.value u)

private lemma w1p_value_sub_eq {d : ℕ}
    (a b : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) :
    W1p.value (a - b) = W1p.value a - W1p.value b := by
  rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]

private def stepAmplitudeBound (d : ℕ) : ℝ :=
  (2 : ℝ) ^ ((d : ℝ) / 2 + 1)

private lemma one_le_stepAmplitudeBound (d : ℕ) :
    1 ≤ stepAmplitudeBound d :=
  Real.one_le_rpow (by norm_num) (by positivity)

private def stepContractRho (d : ℕ) (α : ℝ) : ℝ :=
  (12 * (2 ^ (3 * d + 8) * ((d : ℝ) + 1) ^ 2) + 4) ^ (-(2 - 2 * α)⁻¹)

private lemma stepContractRho_pos (d : ℕ) (α : ℝ) : 0 < stepContractRho d α :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma stepContractRho_lt_half (d : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    stepContractRho d α < 1 / 2 := by
  set A : ℝ := 12 * (2 ^ (3 * d + 8) * ((d : ℝ) + 1) ^ 2) + 4
  have hA : 4 < A := by
    dsimp only [A]
    linarith [show 0 < 12 * (2 ^ (3 * d + 8) * ((d : ℝ) + 1) ^ 2) by positivity]
  have hexp : (1 / 2 : ℝ) < (2 - 2 * α)⁻¹ := by
    rw [one_div, inv_lt_inv₀ zero_lt_two (by linarith)]
    linarith
  have hpow : (2 : ℝ) < A ^ (2 - 2 * α)⁻¹ :=
    calc (2 : ℝ) = 4 ^ (1 / 2 : ℝ) := by norm_num
      _ < A ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow (by norm_num) hA (by norm_num)
      _ < A ^ (2 - 2 * α)⁻¹ := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hexp
  rw [stepContractRho, Real.rpow_neg (by positivity), one_div,
    inv_lt_inv₀ (by positivity) zero_lt_two]
  exact hpow

private lemma stepContractRho_decay (d : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    6 * (2 ^ (3 * d + 8) * ((d : ℝ) + 1) ^ 2) * stepContractRho d α ^ (2 - 2 * α) ≤ 1 / 2 := by
  set D : ℝ := 2 ^ (3 * d + 8) * ((d : ℝ) + 1) ^ 2
  have hrpow : stepContractRho d α ^ (2 - 2 * α) = (12 * D + 4)⁻¹ := by
    rw [stepContractRho, ← Real.rpow_mul (by positivity), neg_mul,
      inv_mul_cancel₀ (by linarith), Real.rpow_neg_one]
  rw [hrpow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) zero_lt_two]
  linarith

private def stepSmallDelta (d : ℕ) (α Λ : ℝ) : ℝ :=
  stepContractRho d α ^ ((d : ℝ) + 2 * α) / (96 * Λ)

private lemma stepSmallDelta_mem_Ioo (d : ℕ) {α Λ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΛ : 1 ≤ Λ) :
    stepSmallDelta d α Λ ∈ Set.Ioo 0 1 := by
  have hρ0 := stepContractRho_pos d α
  have hρ1 : stepContractRho d α < 1 := (stepContractRho_lt_half d hα0 hα1).trans (by norm_num)
  have hpow0 := Real.rpow_pos_of_pos hρ0 ((d : ℝ) + 2 * α)
  have hpow1 := Real.rpow_le_one hρ0.le hρ1.le (by positivity : 0 ≤ (d : ℝ) + 2 * α)
  refine ⟨div_pos hpow0 (by positivity), ?_⟩
  rw [stepSmallDelta, div_lt_one (by positivity)]
  linarith

private lemma inner_grad_harmonic_sub_zero (n : ℕ)
    {w h : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hwh : w - h ∈ w1p0Submodule volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
    (hh_harm : ∀ φ : W1p0 volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (fun _ => 1) 0 0 h φ = 0) :
    ⟪W1p.gradient h, W1p.gradient (w - h)⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have h0 := hh_harm ⟨w - h, hwh⟩
  rw [energyFormH1_zero_zero_eq_setIntegral] at h0
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans h0
  simp [EuclideanSpace.inner_eq_star_dotProduct]

private lemma norm_grad_sub_sq_le_of_harmonic (n : ℕ)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} (hG_meas : Measurable (Function.uncurry G))
    {δ Λ : ℝ} (hδ0 : 0 < δ) (hG_bd : ∀ x z, 0 ≤ G x z ∧ G x z ≤ Λ * (1 + z ^ 2))
    {w h : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hwh : w - h ∈ w1p0Submodule volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
    (hh_harm : ∀ φ : W1p0 volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (fun _ => 1) 0 0 h φ = 0)
    (hw_min : IsPerturbedDirichletMinimizer G δ
      (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) w) :
    ‖W1p.gradient (w - h)‖ ^ 2 ≤
      δ * ∫ x in unitBallOpens (EuclideanSpace ℝ (Fin (n + 1))), G x (W1p.value h x) := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))
  have hB1_lt : volume (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ := by
    rw [coe_unitBallOpens]
    exact (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin (n + 1)))) (r := 1)).ne
  have hinner0 := inner_grad_harmonic_sub_zero n hwh hh_harm
  have hpyth : ‖W1p.gradient w‖ ^ 2 = ‖W1p.gradient h‖ ^ 2 + ‖W1p.gradient (w - h)‖ ^ 2 := by
    have hw_split : W1p.gradient w = W1p.gradient h + W1p.gradient (w - h) :=
      eq_add_of_sub_eq' (W1p.gradient_sub w h).symm
    rw [hw_split, norm_add_sq_real, hinner0]
    ring
  have hhw : h - w ∈ w1p0Submodule volume B 2 := by
    rw [← neg_sub]
    exact Submodule.neg_mem (w1p0Submodule volume B 2).toSubmodule hwh
  have henergy := hw_min.le_of_sub_mem hhw
  rw [perturbedDirichletEnergy_eq_norm_gradient_sq_add G δ B w
      (integrableOn_comp_value_of_nonneg_of_le_mul_one_add_sq hB1_lt hG_meas hG_bd w),
    perturbedDirichletEnergy_eq_norm_gradient_sq_add G δ B h
      (integrableOn_comp_value_of_nonneg_of_le_mul_one_add_sq hB1_lt hG_meas hG_bd h)] at henergy
  have hw_G_nonneg : 0 ≤ δ * ∫ x in B, G x (W1p.value w x) :=
    mul_nonneg hδ0.le
      (setIntegral_nonneg B.isOpen.measurableSet fun x _ => (hG_bd x _).1)
  linarith

private lemma setIntegral_potential_le_mul (n : ℕ)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {Λ : ℝ}
    (hG_bd : ∀ x z, 0 ≤ G x z ∧ G x z ≤ Λ * (1 + z ^ 2))
    (h : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2) :
    ∫ x in unitBallOpens (EuclideanSpace ℝ (Fin (n + 1))), G x (W1p.value h x) ≤
      Λ * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) +
        ‖W1p.value h‖ ^ 2) := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))
  have hB1_lt : volume (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ := by
    rw [coe_unitBallOpens]
    exact (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin (n + 1)))) (r := 1)).ne
  have hdom : IntegrableOn (fun x => Λ * (1 + (W1p.value h x) ^ 2)) B volume :=
    ((integrableOn_const hB1_lt).add (Lp.memLp (W1p.value h)).integrable_sq).const_mul Λ
  calc ∫ x in B, G x (W1p.value h x)
      ≤ ∫ x in B, Λ * (1 + (W1p.value h x) ^ 2) :=
        integral_mono_of_nonneg (ae_of_all _ fun x => (hG_bd x _).1) hdom
          (ae_of_all _ fun x => (hG_bd x _).2)
    _ = Λ * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) +
          ‖W1p.value h‖ ^ 2) := by
        have hnorm_sq : ∫ x in (B : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            (W1p.value h x) ^ 2 = ‖W1p.value h‖ ^ 2 := by
          have h1 := Lp.integral_norm_sq_eq_norm_sq (W1p.value h)
          simpa only [Real.norm_eq_abs, sq_abs] using h1
        have hvol_eq : volume.real (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
          rw [coe_unitBallOpens]
        rw [integral_const_mul, integral_add (integrableOn_const hB1_lt)
          (Lp.memLp (W1p.value h)).integrable_sq, setIntegral_const, smul_eq_mul, mul_one,
          hvol_eq, hnorm_sq]

private lemma harmonic_absorb_real {δ Λ V₁ gw vh vwh vw : ℝ}
    (hδ0 : 0 < δ) (hΛ0 : 0 ≤ Λ) (h48 : 48 * δ * Λ ≤ 1) (hV₁ : 0 < V₁)
    (hgw0 : 0 ≤ gw) (hvw : vw ≤ V₁) (hvwh : vwh ≤ 4 * gw)
    (hvh : vh ≤ 2 * vw + 2 * vwh) (hgrad : gw ≤ δ * Λ * (V₁ + vh)) :
    vwh ≤ 24 * δ * Λ * V₁ ∧ vh ≤ 3 * V₁ := by
  have hδΛ0 : 0 ≤ δ * Λ := mul_nonneg hδ0.le hΛ0
  have h1 : gw ≤ 3 * δ * Λ * V₁ + 8 * δ * Λ * gw :=
    calc gw ≤ δ * Λ * (V₁ + vh) := hgrad
      _ ≤ δ * Λ * (V₁ + (2 * V₁ + 2 * (4 * gw))) := by gcongr; linarith
      _ = 3 * δ * Λ * V₁ + 8 * δ * Λ * gw := by ring
  have h8 : 8 * δ * Λ ≤ 1 / 2 := by
    have : (8 : ℝ) * (δ * Λ) ≤ 1 / 2 := by linarith
    linarith
  have h8gw : 8 * δ * Λ * gw ≤ (1 / 2) * gw := mul_le_mul_of_nonneg_right h8 hgw0
  have hgw_bd : gw ≤ 6 * δ * Λ * V₁ := by linarith
  have hvwh_bd : vwh ≤ 24 * δ * Λ * V₁ := by linarith
  have h24 : 24 * δ * Λ ≤ 1 / 2 := by
    have : (24 : ℝ) * (δ * Λ) ≤ 1 / 2 := by linarith
    linarith
  have h24V : 24 * δ * Λ * V₁ ≤ (1 / 2) * V₁ := mul_le_mul_of_nonneg_right h24 hV₁.le
  exact ⟨hvwh_bd, by linarith⟩

private lemma harmonic_replacement_L2_algebra (n : ℕ) {δ Λ : ℝ}
    (hδ0 : 0 < δ) (hΛ0 : 0 ≤ Λ) (h48δΛ : 48 * δ * Λ ≤ 1)
    {w h : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hwh : w - h ∈ w1p0Submodule volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
    (hw_L2 : (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (W1p.value w x) ^ 2 ∂volume) ≤ 1)
    (hgrad_diff_le : ‖W1p.gradient (w - h)‖ ^ 2 ≤
      δ * Λ * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) +
        ‖W1p.value h‖ ^ 2)) :
    ‖W1p.value (w - h)‖ ^ 2 ≤
        24 * δ * Λ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      ‖W1p.value h‖ ^ 2 ≤
        3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  set V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hV₁_pos : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  have hw_val_sq : ‖W1p.value w‖ ^ 2 ≤ V₁ := by
    have hnorm : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (W1p.value w x) ^ 2 = ‖W1p.value w‖ ^ 2 := by
      simp only [← coe_unitBallOpens]
      simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq (W1p.value w)
    rw [← hnorm]
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hV₁_pos] at hw_L2
    linarith
  have hpoincare : ‖W1p.value (w - h)‖ ^ 2 ≤ 4 * ‖W1p.gradient (w - h)‖ ^ 2 := by
    have hp := W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      ((coe_unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))).subset) hwh
    have hn1 : 0 ≤ ‖W1p.value (w - h)‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖W1p.gradient (w - h)‖ := norm_nonneg _
    nlinarith
  have hh_val_sq : ‖W1p.value h‖ ^ 2 ≤ 2 * ‖W1p.value w‖ ^ 2 + 2 * ‖W1p.value (w - h)‖ ^ 2 := by
    have hh_eq : W1p.value h = W1p.value w - W1p.value (w - h) := by
      rw [w1p_value_sub_eq, sub_sub_cancel]
    have htri : ‖W1p.value h‖ ≤ ‖W1p.value w‖ + ‖W1p.value (w - h)‖ := by
      rw [hh_eq]
      exact norm_sub_le (W1p.value w) (W1p.value (w - h))
    have hn1 : 0 ≤ ‖W1p.value h‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖W1p.value w‖ := norm_nonneg _
    have hn3 : 0 ≤ ‖W1p.value (w - h)‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖W1p.value w‖ - ‖W1p.value (w - h)‖)]
  exact @harmonic_absorb_real δ Λ V₁
    (‖W1p.gradient (w - h)‖ ^ 2) (‖W1p.value h‖ ^ 2) (‖W1p.value (w - h)‖ ^ 2) (‖W1p.value w‖ ^ 2)
    hδ0 hΛ0 h48δΛ hV₁_pos (sq_nonneg _) hw_val_sq hpoincare hh_val_sq hgrad_diff_le

private lemma exists_harmonic_replacement_L2_bounds (n : ℕ)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} (hG_meas : Measurable (Function.uncurry G))
    {δ Λ : ℝ} (hδ0 : 0 < δ) (hΛ0 : 0 ≤ Λ) (h48δΛ : 48 * δ * Λ ≤ 1)
    (hG_bd : ∀ x z, 0 ≤ G x z ∧ G x z ≤ Λ * (1 + z ^ 2))
    {w : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hw_L2 : (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (W1p.value w x) ^ 2 ∂volume) ≤ 1)
    (hw_min : IsPerturbedDirichletMinimizer G δ
      (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) w) :
    ∃ (h : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
      (H : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      HarmonicOnNhd H (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (W1p.value h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1))))] H ∧
      ‖W1p.value (w - h)‖ ^ 2 ≤
        24 * δ * Λ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      ‖W1p.value h‖ ^ 2 ≤
        3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  obtain ⟨h, hwh, hh_harm, ⟨H, hH_harm, hH_ae⟩, _⟩ :=
    exists_sub_mem_w1p0Submodule_harmonicOnNhd_ae_eq_of_subset_ball
      ((coe_unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))).subset) w
  have hgrad_le : ‖W1p.gradient (w - h)‖ ^ 2 ≤
      δ * Λ * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) +
        ‖W1p.value h‖ ^ 2) :=
    (norm_grad_sub_sq_le_of_harmonic n hG_meas hδ0 hG_bd hwh hh_harm hw_min).trans
      ((mul_le_mul_of_nonneg_left (setIntegral_potential_le_mul n hG_bd h) hδ0.le).trans_eq
        (mul_assoc δ Λ _).symm)
  obtain ⟨h1, h2⟩ :=
    harmonic_replacement_L2_algebra n hδ0 hΛ0 h48δΛ hwh hw_L2 hgrad_le
  exact ⟨h, H, hH_harm, hH_ae, h1, h2⟩

private lemma harmonic_origin_abs_le_stepAmplitudeBound (n : ℕ)
    {H : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hH_harm : HarmonicOnNhd H (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))))
    (hH_sq_int : IntegrableOn (fun x => ‖H x - 0‖ ^ 2) (Metric.ball 0 1) volume)
    (hH_sq_le : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, H x ^ 2 ≤
      3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    |H 0| ≤ stepAmplitudeBound (n + 1) := by
  set V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hV₁_pos : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  have hsub_half : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) ⊆
      (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [coe_unitBallOpens]
    exact Metric.closedBall_subset_ball (by norm_num)
  have hpt := (hH_harm.mono hsub_half).measureReal_ball_mul_norm_sq_le_setIntegral (μ := volume)
  have hVhalf : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)) =
      (1 / 2 : ℝ) ^ (n + 1) * V₁ := by
    dsimp only [V₁]
    rw [Measure.addHaar_real_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin (n + 1))) (by norm_num),
      finrank_euclideanSpace_fin]
  have hint_mono : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2), H x ^ 2 ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, H x ^ 2 := by
    have h := setIntegral_mono_set
      (by simpa only [sub_zero] using hH_sq_int)
      (ae_of_all _ fun _ => sq_nonneg _)
      (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)).eventuallySubset
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have h_half_le : (1 / 2 : ℝ) ^ (n + 1) * V₁ * |H 0| ^ 2 ≤ 3 * V₁ := by
    rw [hVhalf] at hpt
    simp only [Real.norm_eq_abs, sq_abs] at hpt
    rw [← sq_abs (H 0)] at hpt
    exact hpt.trans (hint_mono.trans hH_sq_le)
  have h2mul : V₁ * |H 0| ^ 2 ≤ V₁ * (3 * (2 : ℝ) ^ (n + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left h_half_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))
    have hlhs : (2 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) ^ (n + 1) * V₁ * |H 0| ^ 2) =
        V₁ * |H 0| ^ 2 := by
      rw [← mul_assoc, ← mul_assoc, ← mul_pow]
      norm_num
    have hrhs : (2 : ℝ) ^ (n + 1) * (3 * V₁) = V₁ * (3 * (2 : ℝ) ^ (n + 1)) := by ring
    linarith
  have hsq_le : |H 0| ^ 2 ≤ 3 * (2 : ℝ) ^ (n + 1) := le_of_mul_le_mul_left h2mul hV₁_pos
  have hM_sq : stepAmplitudeBound (n + 1) ^ 2 = 4 * (2 : ℝ) ^ (n + 1) := by
    dsimp only [stepAmplitudeBound]
    rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (((n + 1 : ℕ) : ℝ) / 2 + 1) * 2 = ((n + 1 : ℕ) : ℝ) + 2 := by ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    norm_num
    ring
  have h34 : (3 : ℝ) * (2 : ℝ) ^ (n + 1) ≤ 4 * (2 : ℝ) ^ (n + 1) := by gcongr; norm_num
  have hM_nonneg : 0 ≤ stepAmplitudeBound (n + 1) := by
    dsimp only [stepAmplitudeBound]
    positivity
  exact le_of_sq_le_sq (hsq_le.trans (h34.trans_eq hM_sq.symm)) hM_nonneg

end OneStepHelpers

/-! ### Section 2 Main Theorems -/

/-- **One-step Campanato decay lemma.** For any dimension `d ≥ 1`, there exists `M = M(d) ≥ 1`
such that for any `α ∈ (0, 1)`, there exists `ρ = ρ(d, α) ∈ (0, 1/2)` such that for any
`Λ ≥ 1`, there exists `δ₁ = δ₁(d, α, Λ) ∈ (0, 1)` so that any minimizer `w ∈ W^{1,2}(B_1)` of
`perturbedDirichletEnergy G δ B_1` with `0 < δ ≤ δ₁`, `0 ≤ G(x, z) ≤ Λ(1 + z²)`, and
`⨍_{B_1} w² ≤ 1` satisfies `ρ^(-2α) ⨍_{B_ρ} (w - m)² ≤ 1` for `m = h(0)` with `|m| ≤ M`. -/
theorem holder_lemma {d : ℕ} (hd : 0 < d) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ {α : ℝ}, 0 < α → α < 1 →
        ∃ ρ : ℝ, ρ ∈ Set.Ioo 0 (1 / 2) ∧
          ∀ {Λ : ℝ}, 1 ≤ Λ →
            ∃ δ₁ : ℝ, δ₁ ∈ Set.Ioo 0 1 ∧
              ∀ {G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ},
                Measurable (Function.uncurry G) →
                (∀ x z, 0 ≤ G x z ∧ G x z ≤ Λ * (1 + z ^ 2)) →
                ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 δ₁ →
                ∀ {w : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
                  (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
                    (W1p.value w x) ^ 2 ∂volume) ≤ 1 →
                  IsPerturbedDirichletMinimizer G δ
                    (unitBallOpens (EuclideanSpace ℝ (Fin d))) w →
                  ∃ m : ℝ, |m| ≤ M ∧
                    (1 / ρ ^ (2 * α)) *
                      ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
                        (W1p.value w x - m) ^ 2 ∂volume ≤ 1 := by
  refine ⟨stepAmplitudeBound d, one_le_stepAmplitudeBound d, fun {α} hα0 hα1 => ?_⟩
  refine ⟨stepContractRho d α, ⟨stepContractRho_pos d α, stepContractRho_lt_half d hα0 hα1⟩,
    fun {Λ} hΛ => ?_⟩
  refine ⟨stepSmallDelta d α Λ, stepSmallDelta_mem_Ioo d hα0 hα1 hΛ,
    fun {G} hG_meas hG_bd {δ} hδ {w} hw_L2 hw_min => ?_⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_eq_add_one] at hn
  subst hn
  set ρ := stepContractRho (n + 1) α
  set δ₁ := stepSmallDelta (n + 1) α Λ
  have hρ0 : 0 < ρ := stepContractRho_pos (n + 1) α
  have hρ_half : ρ < 1 / 2 := stepContractRho_lt_half (n + 1) hα0 hα1
  have hρ1 : ρ < 1 := hρ_half.trans (by norm_num)
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ ≤ δ₁ := hδ.2
  have hρ_pow_le : ρ ^ ((n + 1 : ℕ) + 2 * α) ≤ 1 :=
    Real.rpow_le_one hρ0.le hρ1.le (by positivity)
  have h48δΛ : 48 * δ * Λ ≤ 1 :=
    calc 48 * δ * Λ ≤ 48 * δ₁ * Λ := by gcongr
      _ = ρ ^ ((n + 1 : ℕ) + 2 * α) / 2 := by
          simp only [δ₁, stepSmallDelta]
          field_simp [hΛ]
          ring
      _ ≤ 1 / 2 := by gcongr
      _ ≤ 1 := by norm_num
  set V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hV₁_pos : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  obtain ⟨h, H, hH_harm, hH_ae, hval_diff_bd, hh_val_bd⟩ :=
    exists_harmonic_replacement_L2_bounds n hG_meas hδ0 (zero_le_one.trans hΛ) h48δΛ hG_bd
      hw_L2 hw_min
  have hH_ae_ball : (W1p.value h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)] H := by
    simpa only [coe_unitBallOpens] using hH_ae
  have hH_memLp : MemLp H 2 (volume.restrict (Metric.ball 0 1)) :=
    (memLp_value_unitBall h).ae_eq hH_ae_ball
  have hH_sq_int : IntegrableOn (fun x => ‖H x - 0‖ ^ 2) (Metric.ball 0 1) volume := by
    rw [IntegrableOn]
    simpa only [sub_zero] using hH_memLp.integrable_norm_pow two_ne_zero
  have hH_sq_eq : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, H x ^ 2 =
      ‖W1p.value h‖ ^ 2 := by
    have h1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (W1p.value h x) ^ 2 = ‖W1p.value h‖ ^ 2 := by
      simp only [← coe_unitBallOpens]
      simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq (W1p.value h)
    rw [← h1]
    exact integral_congr_ae (hH_ae_ball.symm.mono fun _ hx => by dsimp only; rw [hx])
  set m : ℝ := H 0
  have hm_bd : |m| ≤ stepAmplitudeBound (n + 1) :=
    harmonic_origin_abs_le_stepAmplitudeBound n hH_harm hH_sq_int (hH_sq_eq.trans_le hh_val_bd)
  have hH_harm_ball : HarmonicOnNhd H (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    simpa only [coe_unitBallOpens] using hH_harm
  have hmean : ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, H y ∂volume = m := by
    have hsub_ρ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      Metric.closedBall_subset_ball (hρ_half.trans (by norm_num))
    exact (hH_harm_ball.mono hsub_ρ).setAverage_ball_eq hρ0
  have hharm_decay :=
    hH_harm_ball.setIntegral_ball_norm_sub_setAverage_sq_le hH_sq_int hρ0.le hρ1.le
  simp only [sub_zero, Real.norm_eq_abs, sq_abs, finrank_euclideanSpace_fin, div_one, hH_sq_eq,
    hmean] at hharm_decay
  have hharm_bd : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, (H x - m) ^ 2 ≤
      3 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) * ρ ^ (n + 1 + 2) * V₁ :=
    calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, (H x - m) ^ 2
        ≤ 2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2 * ρ ^ (n + 1 + 2) *
            ‖W1p.value h‖ ^ 2 := hharm_decay
      _ ≤ 2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2 * ρ ^ (n + 1 + 2) * (3 * V₁) :=
          mul_le_mul_of_nonneg_left hh_val_bd (by positivity)
      _ = _ := by ring
  have hsub_ae_ball : (W1p.value (w - h) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
      W1p.value w - W1p.value h := by
    simpa only [coe_unitBallOpens] using W1p.value_sub_ae w h
  have hae_wh : (fun x => W1p.value w x - H x) =ᵐ[volume.restrict (Metric.ball 0 ρ)]
      W1p.value (w - h) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρ1.le)
        hH_ae_ball,
      ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρ1.le) hsub_ae_ball]
      with x hHx hsub
    rw [← hHx, hsub, Pi.sub_apply]
  have hwh_ball_bd : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ,
      (W1p.value w x - H x) ^ 2 ≤ 24 * δ * Λ * V₁ := by
    rw [integral_congr_ae (show (fun x => (W1p.value w x - H x) ^ 2) =ᵐ[
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ)]
        fun x => (W1p.value (w - h) x) ^ 2 from
      hae_wh.mono fun _ hx => congr_arg (fun t : ℝ => t ^ 2) hx)]
    have hmono := setIntegral_mono_set (memLp_value_unitBall (w - h)).integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _) (Metric.ball_subset_ball hρ1.le).eventuallySubset
    have hnorm_eq : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (W1p.value (w - h) x) ^ 2 = ‖W1p.value (w - h)‖ ^ 2 := by
      simp only [← coe_unitBallOpens]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Lp.integral_norm_sq_eq_norm_sq (W1p.value (w - h))
    exact (hmono.trans_eq hnorm_eq).trans hval_diff_bd
  have hH_memLp_ρ :
      MemLp H 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ)) := by
    have h1 := hH_memLp.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ)
    rwa [Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_left.2 (Metric.ball_subset_ball hρ1.le)] at h1
  have hw_m_int : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ,
      (W1p.value w x - m) ^ 2 ≤
      48 * δ * Λ * V₁ +
        6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) * ρ ^ (n + 1 + 2) * V₁ := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have h1 : IntegrableOn (fun x => (W1p.value w x - H x) ^ 2) (Metric.ball 0 ρ) volume := by
      rw [IntegrableOn]
      exact ((memLp_value_unitBall (w - h)).integrable_sq.mono_measure
        (Measure.restrict_mono (Metric.ball_subset_ball hρ1.le) le_rfl)).congr
        (hae_wh.symm.mono fun x hx => by dsimp only; rw [hx])
    have h2 : IntegrableOn (fun x => (H x - m) ^ 2) (Metric.ball 0 ρ) volume := by
      rw [IntegrableOn]
      have h2' := (hH_memLp_ρ.sub (memLp_const m)).integrable_norm_pow two_ne_zero
      simp only [Real.norm_eq_abs, sq_abs] at h2'
      exact h2'
    calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, (W1p.value w x - m) ^ 2
        ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ,
            (2 * (W1p.value w x - H x) ^ 2 + 2 * (H x - m) ^ 2) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
            ((h1.const_mul 2).add (h2.const_mul 2)) (ae_of_all _ fun x => ?_)
          dsimp only
          have hsub_eq : W1p.value w x - m = (W1p.value w x - H x) + (H x - m) := by ring
          rw [hsub_eq]
          nlinarith [sq_nonneg ((W1p.value w x - H x) - (H x - m))]
      _ = 2 * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ,
            (W1p.value w x - H x) ^ 2) +
          2 * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, (H x - m) ^ 2) := by
          rw [integral_add (h1.const_mul 2) (h2.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (24 * δ * Λ * V₁) +
          2 * (3 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) *
            ρ ^ (n + 1 + 2) * V₁) := by gcongr
      _ = _ := by ring
  refine ⟨m, hm_bd, ?_⟩
  have hVρ_eq : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ) =
      ρ ^ (n + 1) * V₁ := by
    dsimp only [V₁]
    rw [Measure.addHaar_real_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin (n + 1))) hρ0,
      finrank_euclideanSpace_fin]
  rw [setAverage_eq, smul_eq_mul, hVρ_eq]
  have hterm1 : (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ * (48 * δ * Λ * V₁)) ≤ 1 / 2 :=
    calc (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ * (48 * δ * Λ * V₁))
        = 48 * δ * Λ * (ρ ^ ((n + 1 : ℕ) + 2 * α))⁻¹ := by
          rw [← Real.rpow_natCast ρ (n + 1), Real.rpow_add hρ0]
          field_simp [hV₁_pos.ne', (Real.rpow_pos_of_pos hρ0 _).ne']
      _ ≤ 48 * δ₁ * Λ * (ρ ^ ((n + 1 : ℕ) + 2 * α))⁻¹ := by gcongr
      _ = 1 / 2 := by
          simp only [δ₁, stepSmallDelta]
          field_simp [hΛ, (Real.rpow_pos_of_pos hρ0 _).ne']
          ring
  have hterm2 : (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ *
      (6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) *
        ρ ^ (n + 1 + 2) * V₁)) ≤ 1 / 2 := by
    have hpow_eq : ρ ^ (n + 1 + 2) / (ρ ^ (2 * α) * ρ ^ (n + 1)) = ρ ^ (2 - 2 * α) := by
      rw [← Real.rpow_natCast ρ (n + 1 + 2), ← Real.rpow_natCast ρ (n + 1),
        ← Real.rpow_add hρ0, ← Real.rpow_sub hρ0]
      congr 1
      push_cast
      ring
    calc (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ *
          (6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) *
            ρ ^ (n + 1 + 2) * V₁))
        = 6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) *
            (ρ ^ (n + 1 + 2) / (ρ ^ (2 * α) * ρ ^ (n + 1))) := by
          field_simp [hV₁_pos.ne', (pow_pos hρ0 _).ne', (Real.rpow_pos_of_pos hρ0 _).ne']
      _ = 6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) * ρ ^ (2 - 2 * α) := by
          rw [hpow_eq]
      _ ≤ 1 / 2 := by
          have hdb := stepContractRho_decay (n + 1) hα0 hα1
          push_cast at hdb ⊢
          exact hdb
  calc (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, (W1p.value w x - m) ^ 2)
      ≤ (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ *
          (48 * δ * Λ * V₁ +
            6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) *
              ρ ^ (n + 1 + 2) * V₁)) := by gcongr
    _ = (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ * (48 * δ * Λ * V₁)) +
        (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ *
          (6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) *
            ρ ^ (n + 1 + 2) * V₁)) := by ring
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hterm1 hterm2
    _ = 1 := by norm_num

/-- **Interior Campanato Hölder regularity on `closedBall 0 (1 / 2)`.** For `d ≥ 1`, `α ∈ (0, 1)`,
and `K ≥ 1`, there exist `δ₀ ∈ (0, 1)` and `C > 0` depending only on `d`, `α`, and `K` such that
for any measurable `F` with `0 ≤ F(x, z) ≤ K(1 + z²)`, any `δ ∈ (0, δ₀]`, and any minimizer
`u ∈ W^{1,2}(B_1)` of `perturbedDirichletEnergy F δ B_1` with `⨍_{B_1} u² ≤ 1`, the precise
representative `u*` agrees with `u` almost everywhere on `B_1` and satisfies `|u* x| ≤ C / 2` and
`[u*]_{α, closedBall 0 (1 / 2)} ≤ C / 2`. -/
theorem holder_proposition {d : ℕ} (hd : 0 < d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ δ₀ : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}, Measurable (Function.uncurry F) →
        (∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2)) →
        ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 δ₀ →
        ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
          (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
            (W1p.value u x) ^ 2 ∂volume) ≤ 1 →
          IsPerturbedDirichletMinimizer F δ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            |preciseRepresentative volume (W1p.value u) x| ≤ C / 2) ∧
          HolderOnWith (C / 2).toNNReal ⟨α, hα0.le⟩
            (preciseRepresentative volume (W1p.value u))
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
          (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
            preciseRepresentative volume (W1p.value u) := by
  obtain ⟨δ₀, C₀, hδ₀, hC₀, hmain⟩ :=
    exists_holderOnWith_preciseRepresentative_of_isPerturbedDirichletMinimizer hd hα0 hα1 hK
  refine ⟨δ₀, hδ₀, 2 * C₀, by positivity, fun {F} hF_meas hF_bd {δ} hδ {u} hu_L2 hu_min => ?_⟩
  obtain ⟨hlinfty, hholder, _, hae⟩ := hmain hF_meas hF_bd hδ hu_L2 hu_min
  have hhalf : (2 * C₀) / 2 = C₀ := by ring
  rw [hhalf]
  exact ⟨hlinfty, hholder, hae⟩

/-- **Full $C^{0,\alpha}(\overline{B_{1/2}})$ norm bound for perturbed Dirichlet minimizers.**
Under the hypotheses of `holder_proposition`, the precise representative `u*` satisfies
`|u* x| ≤ C`, `HolderOnWith C.toNNReal ⟨α, hα0.le⟩ u* (closedBall 0 (1 / 2))`, and
`|u* x| + dist (u* x) (u* y) / dist x y ^ α ≤ C` for all distinct `x, y ∈ closedBall 0 (1 / 2)`. -/
theorem holder_proposition_norm {d : ℕ} (hd : 0 < d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ δ₀ : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}, Measurable (Function.uncurry F) →
        (∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2)) →
        ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 δ₀ →
        ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
          (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
            (W1p.value u x) ^ 2 ∂volume) ≤ 1 →
          IsPerturbedDirichletMinimizer F δ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            |preciseRepresentative volume (W1p.value u) x| ≤ C) ∧
          HolderOnWith C.toNNReal ⟨α, hα0.le⟩
            (preciseRepresentative volume (W1p.value u))
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
              x ≠ y →
                |preciseRepresentative volume (W1p.value u) x| +
                  dist (preciseRepresentative volume (W1p.value u) x)
                    (preciseRepresentative volume (W1p.value u) y) /
                    dist x y ^ α ≤ C) ∧
          (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
            preciseRepresentative volume (W1p.value u) := by
  obtain ⟨δ₀, hδ₀, C, hC, hmain⟩ := holder_proposition hd hα0 hα1 hK
  refine ⟨δ₀, hδ₀, C, hC, fun {F} hF_meas hF_bd {δ} hδ {u} hu_L2 hu_min => ?_⟩
  obtain ⟨hlinfty, hholder, hae⟩ := hmain hF_meas hF_bd hδ hu_L2 hu_min
  have hC2_le : C / 2 ≤ C := by linarith
  refine ⟨fun x hx => (hlinfty x hx).trans hC2_le,
    hholder.mono_const (Real.toNNReal_le_toNNReal hC2_le), fun x hx y hy hxy => ?_, hae⟩
  have hdist_le := hholder.dist_le hx hy
  rw [Real.coe_toNNReal _ (by positivity)] at hdist_le
  have hdist_le' : dist (preciseRepresentative volume (W1p.value u) x)
      (preciseRepresentative volume (W1p.value u) y) ≤ (C / 2) * dist x y ^ α := hdist_le
  have hrpow_pos : 0 < dist x y ^ α := Real.rpow_pos_of_pos (dist_pos.2 hxy) α
  have hquot : dist (preciseRepresentative volume (W1p.value u) x)
      (preciseRepresentative volume (W1p.value u) y) / dist x y ^ α ≤ C / 2 :=
    (div_le_iff₀ hrpow_pos).2 hdist_le'
  linarith [hlinfty x hx]

/-! ### Private helpers for the Alt--Phillips Hölder regularity corollary -/

section AltPhillipsHelpers

private lemma altPhillips_rescaled_potential_bound {γ a lam : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ha : 1 ≤ a) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    0 ≤ lam * a ^ (γ - 1) * (max z 0) ^ γ ∧
      lam * a ^ (γ - 1) * (max z 0) ^ γ ≤ 1 * (1 + z ^ 2) := by
  have ha_pos : 0 < a := by linarith
  have hpos_rpow : 0 ≤ (max z 0) ^ γ := Real.rpow_nonneg (le_max_right z 0) γ
  have ha_rpow_nonneg : 0 ≤ a ^ (γ - 1) := Real.rpow_nonneg ha_pos.le _
  refine ⟨mul_nonneg (mul_nonneg hlam.1 ha_rpow_nonneg) hpos_rpow, ?_⟩
  have ha_rpow_le : a ^ (γ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by linarith)
  have hlam_a : lam * a ^ (γ - 1) ≤ 1 := by
    nlinarith [hlam.1, hlam.2, ha_rpow_nonneg, ha_rpow_le]
  have h1 : lam * a ^ (γ - 1) * (max z 0) ^ γ ≤ (max z 0) ^ γ := by nlinarith
  have h2 : (max z 0) ^ γ ≤ 1 + z ^ 2 := by
    rcases le_or_gt (max z 0) 1 with hm | hm
    · calc (max z 0) ^ γ ≤ (1 : ℝ) ^ γ := Real.rpow_le_rpow (le_max_right z 0) hm hγ0.le
        _ = 1 := Real.one_rpow γ
        _ ≤ 1 + z ^ 2 := by linarith [sq_nonneg z]
    · have hz1 : 1 < z := (lt_max_iff.1 hm).resolve_right (by norm_num)
      have hz_eq : max z 0 = z := max_eq_left (by linarith)
      rw [hz_eq]
      calc z ^ γ ≤ z ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1.le (by linarith)
        _ = z ^ 2 := Real.rpow_two z
        _ ≤ 1 + z ^ 2 := by linarith
  linarith

private lemma altPhillips_base_potential_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (z : ℝ) :
    0 ≤ (max z 0) ^ γ ∧ (max z 0) ^ γ ≤ 1 * (1 + z ^ 2) := by
  have h := altPhillips_rescaled_potential_bound hγ0 hγ1 le_rfl ⟨zero_le_one, le_rfl⟩ z
  rwa [Real.one_rpow, one_mul, one_mul] at h

private lemma measurable_altPhillips_potential (d : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (c : ℝ) :
    Measurable (Function.uncurry
      fun (_ : EuclideanSpace ℝ (Fin d)) (z : ℝ) => c * (max z 0) ^ γ) :=
  (continuous_const.mul
    ((continuous_snd.max continuous_const).rpow_const fun _ => Or.inr hγ0.le)).measurable

private lemma measurable_altPhillips_base (d : ℕ) {γ : ℝ} (hγ0 : 0 < γ) :
    Measurable (Function.uncurry
      fun (_ : EuclideanSpace ℝ (Fin d)) (z : ℝ) => (max z 0) ^ γ) :=
  ((continuous_snd.max continuous_const).rpow_const fun _ => Or.inr hγ0.le).measurable

private lemma isPerturbedDirichletMinimizer_smul_altPhillips {d : ℕ} {γ lam a : ℝ}
    (ha : 1 ≤ a)
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    (hu_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
      (unitBallOpens (EuclideanSpace ℝ (Fin d))) u) :
    IsPerturbedDirichletMinimizer (fun _ z => lam * a ^ (γ - 1) * (max z 0) ^ γ)
      a⁻¹ (unitBallOpens (EuclideanSpace ℝ (Fin d))) (a⁻¹ • u) := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin d))
  have ha_pos : 0 < a := by linarith
  let F₁ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ z => (max z 0) ^ γ
  let F₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ z => lam * a ^ (γ - 1) * (max z 0) ^ γ
  have henergy_scale : ∀ y : W1p volume B 2,
      perturbedDirichletEnergy F₁ lam B (a • y) =
        a ^ 2 * perturbedDirichletEnergy F₂ a⁻¹ B y := by
    intro y
    rw [perturbedDirichletEnergy_def, perturbedDirichletEnergy_def, ← integral_const_mul (a ^ 2)]
    refine integral_congr_ae ?_
    have hval : W1p.value (a • y) =ᵐ[volume.restrict B]
        fun x => a * W1p.value y x := by
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
      exact (Lp.coeFn_smul a (W1p.value y)).mono fun x hx => by rw [hx, Pi.smul_apply, smul_eq_mul]
    have hgrad : W1p.gradient (a • y) =ᵐ[volume.restrict B]
        fun x => a • W1p.gradient y x := by
      rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
      exact Lp.coeFn_smul a (W1p.gradient y)
    filter_upwards [hval, hgrad] with x hvx hgx
    rw [hvx, hgx, norm_smul, Real.norm_of_nonneg ha_pos.le, mul_pow]
    dsimp only [F₁, F₂]
    have hmax : max (a * W1p.value y x) 0 = a * max (W1p.value y x) 0 := by
      rw [mul_max_of_nonneg (W1p.value y x) 0 ha_pos.le, mul_zero]
    rw [hmax, Real.mul_rpow ha_pos.le (le_max_right _ _)]
    have hexp : a ^ 2 * (a⁻¹ * (lam * a ^ (γ - 1))) = lam * a ^ γ := by
      have h1 : a ^ 2 * (a⁻¹ * (lam * a ^ (γ - 1))) = lam * (a * a ^ (γ - 1)) := by
        field_simp [ha_pos.ne']
      have h2 : a * a ^ (γ - 1) = a ^ γ := by
        conv_lhs => arg 1; rw [← Real.rpow_one a]
        rw [← Real.rpow_add ha_pos, add_sub_cancel]
      rw [h1, h2]
    rw [← mul_assoc lam (a ^ γ) _, ← hexp]
    ring
  rw [isPerturbedDirichletMinimizer_iff]
  intro φ hφ
  have hsub : a • (a⁻¹ • u + φ) - u ∈ w1p0Submodule volume B 2 := by
    rw [smul_add, smul_inv_smul₀ ha_pos.ne', add_sub_cancel_left]
    exact Submodule.smul_mem _ a hφ
  have hmin_a := hu_min (a • (a⁻¹ • u + φ)) hsub
  rw [henergy_scale (a⁻¹ • u + φ)] at hmin_a
  have hu_eq : u = a • (a⁻¹ • u) := (smul_inv_smul₀ ha_pos.ne' u).symm
  have hmin_u : a ^ 2 * perturbedDirichletEnergy F₂ a⁻¹ B (a⁻¹ • u) =
      perturbedDirichletEnergy F₁ lam B u := by
    conv_rhs => rw [hu_eq, henergy_scale (a⁻¹ • u)]
  rw [← hmin_u] at hmin_a
  exact le_of_mul_le_mul_left hmin_a (sq_pos_of_pos ha_pos)

private lemma setAverage_ball_smul_unitBall_le_one {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2)
    {A : ℝ} (hA_sqrt : (Real.sqrt (volume.real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)))⁻¹ ≤ A) (hA1 : 1 ≤ A) :
    ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (W1p.value ((A * (1 + ‖W1p.value u‖))⁻¹ • u) x) ^ 2 ∂volume ≤ 1 := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin d))
  set V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁_pos : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  have hsqrt_pos : 0 < Real.sqrt V₁ := Real.sqrt_pos.2 hV₁_pos
  set a : ℝ := A * (1 + ‖W1p.value u‖)
  have ha_pos : 0 < a := mul_pos (by linarith) (by positivity)
  have hae : (fun x => (W1p.value (a⁻¹ • u) x) ^ 2) =ᵐ[volume.restrict (Metric.ball 0 1)]
      fun x => (a⁻¹) ^ 2 * (W1p.value u x) ^ 2 := by
    have hval : W1p.value (a⁻¹ • u) =ᵐ[volume.restrict B]
        fun x => a⁻¹ * W1p.value u x := by
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
      exact (Lp.coeFn_smul a⁻¹ (W1p.value u)).mono fun x hx => by
        rw [hx, Pi.smul_apply, smul_eq_mul]
    have hval_ball : W1p.value (a⁻¹ • u) =ᵐ[volume.restrict (Metric.ball 0 1)]
        fun x => a⁻¹ * W1p.value u x := by
      simpa only [B, coe_unitBallOpens] using hval
    exact hval_ball.mono fun x hx => by dsimp only; rw [hx, mul_pow]
  rw [average_congr hae]
  simp_rw [← smul_eq_mul (a := (a⁻¹) ^ 2)]
  rw [average_const_smul, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hnorm_sq : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (W1p.value u x) ^ 2 ∂volume = ‖W1p.value u‖ ^ 2 := by
    simp only [← coe_unitBallOpens]
    simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq (W1p.value u)
  rw [hnorm_sq]
  have h1_le_sqrtA : 1 ≤ Real.sqrt V₁ * A := by
    calc (1 : ℝ) = Real.sqrt V₁ * (Real.sqrt V₁)⁻¹ := (mul_inv_cancel₀ hsqrt_pos.ne').symm
      _ ≤ Real.sqrt V₁ * A := mul_le_mul_of_nonneg_left hA_sqrt hsqrt_pos.le
  have hnorm_le : ‖W1p.value u‖ ≤ Real.sqrt V₁ * a := by
    calc ‖W1p.value u‖ ≤ 1 * (1 + ‖W1p.value u‖) := by linarith
      _ ≤ (Real.sqrt V₁ * A) * (1 + ‖W1p.value u‖) :=
          mul_le_mul_of_nonneg_right h1_le_sqrtA (by positivity)
      _ = Real.sqrt V₁ * a := by simp only [a]; ring
  have hnorm_sq_le : ‖W1p.value u‖ ^ 2 ≤ V₁ * a ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg (W1p.value u)) hnorm_le 2
    rwa [mul_pow, Real.sq_sqrt hV₁_pos.le] at hsq
  calc (a⁻¹) ^ 2 * (V₁⁻¹ * ‖W1p.value u‖ ^ 2)
      ≤ (a⁻¹) ^ 2 * (V₁⁻¹ * (V₁ * a ^ 2)) := by gcongr
    _ = 1 := by field_simp [ha_pos.ne', hV₁_pos.ne']

private lemma preciseRepresentative_smul_eq_of_quadOsc {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) {a : ℝ} (ha : 0 < a)
    {α C₀ : ℝ} (hα0 : 0 < α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 (1 / 2))
    (hosc : ∀ r : ℝ, 0 < r → r < 1 / 2 →
      ⨍ y in Metric.ball x r,
        (W1p.value (a⁻¹ • u) y - preciseRepresentative volume (W1p.value (a⁻¹ • u)) x) ^ 2 ∂volume ≤
        C₀ ^ 2 * r ^ (2 * α)) :
    preciseRepresentative volume (W1p.value u) x =
      a * preciseRepresentative volume (W1p.value (a⁻¹ • u)) x := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin d))
  set ũ := a⁻¹ • u
  set c := preciseRepresentative volume (W1p.value ũ) x
  refine preciseRepresentative_eq_of_tendsto (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have hε' : 0 < ε / (a * (2 : ℝ) ^ ((d : ℝ) / 2) * (|C₀| + 1)) := by positivity
  set r₀ : ℝ := (ε / (a * (2 : ℝ) ^ ((d : ℝ) / 2) * (|C₀| + 1)) / 2) ^ α⁻¹
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (half_pos hε') _
  have hr₀_pow : r₀ ^ α < ε / (a * (2 : ℝ) ^ ((d : ℝ) / 2) * (|C₀| + 1)) := by
    dsimp only [r₀]
    rw [← Real.rpow_mul (half_pos hε').le, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
    exact half_lt_self hε'
  have hr_min : 0 < min (1 / 8 : ℝ) (r₀ / 2) := lt_min (by norm_num) (half_pos hr₀)
  filter_upwards [Ioo_mem_nhdsGT hr_min] with r hr
  have hr_pos : 0 < r := hr.1
  have hr18 : r < 1 / 8 := lt_of_lt_of_le hr.2 (min_le_left _ _)
  have hr_r0 : 2 * r < r₀ := by
    have : r < r₀ / 2 := lt_of_lt_of_le hr.2 (min_le_right _ _)
    linarith
  have hsub_ball : Metric.closedBall x r ⊆ Metric.ball x (2 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  have hsub_unit : Metric.ball x (2 * r) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    rw [Metric.mem_closedBall] at hx
    linarith [dist_triangle z x 0]
  have hsub_cb_unit := hsub_ball.trans hsub_unit
  have hint_u_cb : IntegrableOn (W1p.value u) (Metric.closedBall x r) volume :=
    MeasureTheory.MemLp.integrableOn_of_subset
      (memLp_value_unitBall u) one_le_two hsub_cb_unit measure_closedBall_lt_top.ne
  have hint_ũ_cb : IntegrableOn (W1p.value ũ) (Metric.closedBall x r) volume :=
    MeasureTheory.MemLp.integrableOn_of_subset
      (memLp_value_unitBall ũ) one_le_two hsub_cb_unit measure_closedBall_lt_top.ne
  have hint_sub : IntegrableOn (fun y => W1p.value ũ y - c) (Metric.closedBall x r) volume :=
    hint_ũ_cb.sub (integrableOn_const measure_closedBall_lt_top.ne)
  have hint_sub_sq : IntegrableOn (fun y => ‖W1p.value ũ y - c‖ ^ 2)
      (Metric.closedBall x r) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      MeasureTheory.MemLp.integrableOn_norm_sub_sq_of_subset
        (memLp_value_unitBall ũ) hsub_cb_unit measure_closedBall_lt_top.ne c
  have hint_ball_sq : IntegrableOn (fun y => (W1p.value ũ y - c) ^ 2)
      (Metric.ball x (2 * r)) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      MeasureTheory.MemLp.integrableOn_norm_sub_sq_of_subset
        (memLp_value_unitBall ũ) hsub_unit measure_ball_lt_top.ne c
  have hu_ae_cb : W1p.value u =ᵐ[volume.restrict (Metric.closedBall x r)]
      fun y => a * W1p.value ũ y := by
    have hval : W1p.value ũ =ᵐ[volume.restrict B] fun y => a⁻¹ * W1p.value u y := by
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
      exact (Lp.coeFn_smul a⁻¹ (W1p.value u)).mono fun y hy => by
        rw [hy, Pi.smul_apply, smul_eq_mul]
    have hval_ball : W1p.value ũ =ᵐ[volume.restrict (Metric.ball 0 1)]
        fun y => a⁻¹ * W1p.value u y := by
      simpa only [B, coe_unitBallOpens] using hval
    exact (ae_restrict_of_ae_restrict_of_subset hsub_cb_unit hval_ball).mono fun y hy => by
      dsimp only
      rw [hy, mul_inv_cancel_left₀ ha.ne']
  have havg_u : ⨍ y in Metric.closedBall x r, W1p.value u y ∂volume =
      a * ⨍ y in Metric.closedBall x r, W1p.value ũ y ∂volume := by
    rw [average_congr hu_ae_cb]
    simp_rw [← smul_eq_mul (a := a)]
    rw [average_const_smul, smul_eq_mul]
  have havg_sub : (⨍ y in Metric.closedBall x r, W1p.value ũ y ∂volume) - c =
      ⨍ y in Metric.closedBall x r, (W1p.value ũ y - c) ∂volume := by
    rw [setAverage_fun_sub hint_ũ_cb (integrableOn_const measure_closedBall_lt_top.ne),
      setAverage_const (measure_closedBall_pos volume x hr_pos).ne' measure_closedBall_lt_top.ne]
  have hcs := sq_setAverage_norm_le_setAverage_norm_sq
    (measure_closedBall_pos volume x hr_pos).ne' measure_closedBall_lt_top.ne hint_sub hint_sub_sq
  have hnorm_le : |⨍ y in Metric.closedBall x r, (W1p.value ũ y - c) ∂volume| ≤
      ⨍ y in Metric.closedBall x r, |W1p.value ũ y - c| ∂volume := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
    have hni : |∫ y in Metric.closedBall x r, (W1p.value ũ y - c) ∂volume| ≤
        ∫ y in Metric.closedBall x r, |W1p.value ũ y - c| ∂volume := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y => W1p.value ũ y - c)
    exact mul_le_mul_of_nonneg_left hni (inv_nonneg.2 measureReal_nonneg)
  have hcb_ball : ⨍ y in Metric.closedBall x r, (W1p.value ũ y - c) ^ 2 ∂volume ≤
      (2 : ℝ) ^ d * ⨍ y in Metric.ball x (2 * r), (W1p.value ũ y - c) ^ 2 ∂volume := by
    have hV1 := (measureReal_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
    have hmono := setIntegral_mono_set hint_ball_sq (ae_of_all _ fun _ => sq_nonneg _)
      hsub_ball.eventuallySubset
    have hclosed_eq : volume.real (Metric.closedBall x r) =
        r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Measure.addHaar_real_closedBall volume x hr_pos.le, finrank_euclideanSpace_fin]
    have hopen_eq : volume.real (Metric.ball x (2 * r)) =
        (2 * r) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Measure.addHaar_real_ball_of_pos volume x (by positivity), finrank_euclideanSpace_fin]
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hclosed_eq, hopen_eq, mul_pow]
    calc (r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          ∫ y in Metric.closedBall x r, (W1p.value ũ y - c) ^ 2
        ≤ (r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (d))) 1))⁻¹ *
            ∫ y in Metric.ball x (2 * r), (W1p.value ũ y - c) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ d *
            (((2 : ℝ) ^ d * r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
              ∫ y in Metric.ball x (2 * r), (W1p.value ũ y - c) ^ 2) := by
          field_simp [hV1, (pow_pos hr_pos d).ne']
  have hosc_2r := hosc (2 * r) (by positivity) (by linarith)
  have h2d_eq : ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ d := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : ((d : ℝ) / 2) * 2 = d := by ring
    rw [this, Real.rpow_natCast]
  have hr_eq : ((2 * r) ^ α) ^ 2 = (2 * r) ^ (2 * α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hsq_le : |(⨍ y in Metric.closedBall x r, W1p.value ũ y ∂volume) - c| ^ 2 ≤
      ((2 : ℝ) ^ ((d : ℝ) / 2) * |C₀| * (2 * r) ^ α) ^ 2 := by
    rw [havg_sub]
    calc |⨍ y in Metric.closedBall x r, (W1p.value ũ y - c) ∂volume| ^ 2
        ≤ (⨍ y in Metric.closedBall x r, |W1p.value ũ y - c| ∂volume) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2
      _ ≤ ⨍ y in Metric.closedBall x r, (W1p.value ũ y - c) ^ 2 ∂volume := by
          simpa only [Real.norm_eq_abs, sq_abs] using hcs
      _ ≤ (2 : ℝ) ^ d * ⨍ y in Metric.ball x (2 * r), (W1p.value ũ y - c) ^ 2 ∂volume := hcb_ball
      _ ≤ (2 : ℝ) ^ d * (C₀ ^ 2 * (2 * r) ^ (2 * α)) :=
          mul_le_mul_of_nonneg_left hosc_2r (by positivity)
      _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * |C₀| * (2 * r) ^ α) ^ 2 := by
          rw [mul_pow, mul_pow, h2d_eq, sq_abs, hr_eq]
          ring
  have habs_ũ : |(⨍ y in Metric.closedBall x r, W1p.value ũ y ∂volume) - c| ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * |C₀| * (2 * r) ^ α :=
    le_of_sq_le_sq hsq_le (by positivity)
  rw [Real.dist_eq, havg_u, ← mul_sub, abs_mul, abs_of_pos ha]
  have h2r_lt : (2 * r) ^ α < r₀ ^ α := Real.rpow_lt_rpow (by positivity) hr_r0 hα0
  calc a * |(⨍ y in Metric.closedBall x r, W1p.value ũ y ∂volume) - c|
      ≤ a * ((2 : ℝ) ^ ((d : ℝ) / 2) * |C₀| * (2 * r) ^ α) :=
        mul_le_mul_of_nonneg_left habs_ũ ha.le
    _ ≤ a * ((2 : ℝ) ^ ((d : ℝ) / 2) * (|C₀| + 1) * (2 * r) ^ α) := by
        gcongr
        linarith
    _ < a * ((2 : ℝ) ^ ((d : ℝ) / 2) * (|C₀| + 1) * r₀ ^ α) := by gcongr
    _ < a * ((2 : ℝ) ^ ((d : ℝ) / 2) * (|C₀| + 1) *
          (ε / (a * (2 : ℝ) ^ ((d : ℝ) / 2) * (|C₀| + 1)))) := by gcongr
    _ = ε := by
        field_simp [ha.ne', (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) / 2)),
          (by positivity : (0 : ℝ) < |C₀| + 1)]

private lemma holder_cor_lambda_closedBall_half {d : ℕ} (hd : 0 < d)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
        IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
          (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          |preciseRepresentative volume (W1p.value u) x| ≤
            (C / 2) * (1 + ‖W1p.value u‖)) ∧
        HolderOnWith (Real.toNNReal ((C / 2) * (1 + ‖W1p.value u‖))) ⟨α, hα0.le⟩
          (preciseRepresentative volume (W1p.value u))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
        (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
          preciseRepresentative volume (W1p.value u) := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin d))
  obtain ⟨δ₀, C₀, hδ₀, hC₀, hprop⟩ :=
    exists_holderOnWith_preciseRepresentative_of_isPerturbedDirichletMinimizer
      hd hα0 hα1 (le_rfl : (1 : ℝ) ≤ 1)
  set V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁_pos : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  set A : ℝ := max (δ₀⁻¹) (max ((Real.sqrt V₁)⁻¹) 1)
  have hA1 : 1 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hA_delta : δ₀⁻¹ ≤ A := le_max_left _ _
  have hA_sqrt : (Real.sqrt V₁)⁻¹ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨2 * (A * C₀), by positivity, fun {lam} hlam {u} hu_min => ?_⟩
  set a : ℝ := A * (1 + ‖W1p.value u‖)
  have ha1 : 1 ≤ a := by nlinarith [norm_nonneg (W1p.value u)]
  have ha_pos : 0 < a := by linarith
  have ha_inv_mem : a⁻¹ ∈ Set.Ioc 0 δ₀ := by
    refine ⟨inv_pos.2 ha_pos, ?_⟩
    calc a⁻¹ ≤ A⁻¹ := inv_anti₀ (by linarith) (by nlinarith [norm_nonneg (W1p.value u)])
      _ ≤ (δ₀⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hδ₀.1) hA_delta
      _ = δ₀ := inv_inv δ₀
  set ũ : W1p volume B 2 := a⁻¹ • u
  have hũ_L2 : (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (W1p.value ũ x) ^ 2 ∂volume) ≤ 1 :=
    setAverage_ball_smul_unitBall_le_one u hA_sqrt hA1
  have hũ_min := isPerturbedDirichletMinimizer_smul_altPhillips ha1 hu_min
  obtain ⟨hũ_linfty, hũ_holder, hũ_osc, _⟩ := hprop
    (measurable_altPhillips_potential d hγ0 (lam * a ^ (γ - 1)))
    (fun _ z => altPhillips_rescaled_potential_bound hγ0 hγ1 ha1 hlam z)
    ha_inv_mem hũ_L2 hũ_min
  have hpr_eq : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      preciseRepresentative volume (W1p.value u) x =
        a * preciseRepresentative volume (W1p.value ũ) x := fun x hx =>
    preciseRepresentative_smul_eq_of_quadOsc u ha_pos hα0 hx (hũ_osc x hx)
  have hC_eq : (2 * (A * C₀) / 2) * (1 + ‖W1p.value u‖) = a * C₀ := by
    simp only [a]
    ring
  rw [hC_eq]
  refine ⟨fun x hx => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_,
    by simpa only [coe_unitBallOpens] using W1p.ae_eq_preciseRepresentative u⟩
  · rw [hpr_eq x hx, abs_mul, abs_of_pos ha_pos]
    exact mul_le_mul_of_nonneg_left (hũ_linfty x hx) ha_pos.le
  · rw [hpr_eq x hx, hpr_eq y hy, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos ha_pos,
      Real.coe_toNNReal _ (by positivity)]
    have hd_le := hũ_holder.dist_le hx hy
    rw [Real.dist_eq, Real.coe_toNNReal _ hC₀.le] at hd_le
    exact (mul_le_mul_of_nonneg_left hd_le ha_pos.le).trans_eq (by ring)

private lemma holderOnWith_ball_local_of_altPhillips {d : ℕ} (hd : 0 < d)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    (hu_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
      (unitBallOpens (EuclideanSpace ℝ (Fin d))) u)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ r > 0, ∃ L : ℝ≥0, HolderOnWith L ⟨α, hα0.le⟩
      (preciseRepresentative volume (W1p.value u)) (Metric.ball x₀ r) := by
  rw [Metric.mem_ball, dist_zero_right] at hx₀
  set r₀ : ℝ := (1 - ‖x₀‖) / 2
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]
    linarith
  have hr₀_lt_one : r₀ < 1 := by
    dsimp only [r₀]
    linarith [norm_nonneg x₀]
  have hball : dist x₀ 0 + r₀ ≤ 1 := by
    rw [dist_zero_right]
    dsimp only [r₀]
    linarith
  set w := rescaledUnitBallW1p u x₀ r₀ hr₀_pos hball 1 0
  have hw_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ)
      (lam * r₀ ^ 2) (unitBallOpens (EuclideanSpace ℝ (Fin d))) w := by
    refine isPerturbedDirichletMinimizer_rescaledUnitBallW1p_of_bound hr₀_pos hball one_pos 0
      (measurable_altPhillips_base d hγ0)
      (fun _ z => altPhillips_base_potential_bound hγ0 hγ1 z)
      (measurable_altPhillips_base d hγ0)
      (fun _ z => altPhillips_base_potential_bound hγ0 hγ1 z)
      (fun x z => by ring_nf) hu_min
  have hlam_r₀ : lam * r₀ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg hlam.1 (sq_nonneg r₀), ?_⟩
    have hr₀_sq : r₀ ^ 2 ≤ 1 := by nlinarith
    nlinarith [hlam.1, hlam.2]
  obtain ⟨Cw, hCw, hmain_w⟩ := holder_cor_lambda_closedBall_half hd hγ0 hγ1 hα0 hα1
  obtain ⟨_, hw_holder, hw_ae⟩ := hmain_w hlam_r₀ hw_min
  set Kw : ℝ := (Cw / 2) * (1 + ‖W1p.value w‖)
  have hKw_nonneg : 0 ≤ Kw := by positivity
  set g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z => preciseRepresentative volume (W1p.value w) (r₀⁻¹ • (z - x₀))
  have hmaps : MapsTo (fun z : EuclideanSpace ℝ (Fin d) => r₀⁻¹ • (z - x₀))
      (Metric.ball x₀ (r₀ / 2)) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr₀_pos.le),
      ← dist_eq_norm, inv_mul_lt_iff₀ hr₀_pos]
    linarith
  have hg_holder : HolderOnWith (Kw.toNNReal * (r₀⁻¹).toNNReal ^ α) ⟨α, hα0.le⟩
      g (Metric.ball x₀ (r₀ / 2)) := by
    refine HolderOnWith.of_dist_le fun z₁ hz₁ z₂ hz₂ => ?_
    have hy₁ : r₀⁻¹ • (z₁ - x₀) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
      Metric.ball_subset_closedBall (hmaps hz₁)
    have hy₂ : r₀⁻¹ • (z₂ - x₀) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
      Metric.ball_subset_closedBall (hmaps hz₂)
    have hd_w := hw_holder.dist_le hy₁ hy₂
    have hdist_y : dist (r₀⁻¹ • (z₁ - x₀)) (r₀⁻¹ • (z₂ - x₀)) = r₀⁻¹ * dist z₁ z₂ := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hr₀_pos.le)]
      congr 1
      abel_nf
    rw [hdist_y, Real.mul_rpow (inv_nonneg.2 hr₀_pos.le) dist_nonneg] at hd_w
    rw [Real.coe_toNNReal _ hKw_nonneg] at hd_w
    rw [NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal _ hKw_nonneg,
      Real.coe_toNNReal _ (inv_nonneg.2 hr₀_pos.le)]
    exact hd_w.trans_eq (mul_assoc _ _ _).symm
  have hg_cont : ContinuousOn g (Metric.ball x₀ (r₀ / 2)) :=
    hg_holder.continuousOn (Subtype.coe_lt_coe.1 hα0)
  have hu_ae_g : (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Metric.ball x₀ (r₀ / 2))] g := by
    have h1 : (fun y => W1p.value u (x₀ + r₀ • y)) =ᵐ[
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))]
        preciseRepresentative volume (W1p.value w) := by
      have hae_val : (fun y => W1p.value w y) =ᵐ[
          volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
          fun y => W1p.value u (x₀ + r₀ • y) := by
        have h0 : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
            volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
            fun y => 1 * (W1p.value u (x₀ + r₀ • y) - 0) := by
          simpa only [w, coe_unitBallOpens] using
            value_rescaledUnitBallW1p_ae u x₀ hr₀_pos hball 1 0
        exact h0.mono fun y hy => by
          dsimp only at hy
          rw [one_mul, sub_zero] at hy
          exact hy
      have hae1 : (fun y => W1p.value u (x₀ + r₀ • y)) =ᵐ[
          volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
          preciseRepresentative volume (W1p.value w) := hae_val.symm.trans hw_ae
      exact ae_restrict_of_ae_restrict_of_subset
        (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)) hae1
    have hball_eq : Metric.ball (-(r₀⁻¹ • x₀) + r₀⁻¹ • x₀) (r₀⁻¹ * (r₀ / 2)) =
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
      rw [neg_add_cancel]
      congr 1
      field_simp [hr₀_pos.ne']
    rw [← hball_eq] at h1
    have h2 := ae_restrict_ball_add_smul (-(r₀⁻¹ • x₀)) x₀ (inv_pos.2 hr₀_pos) (r₀ / 2) h1
    refine h2.mono fun z hz => ?_
    dsimp only [g] at hz ⊢
    have harg1 : -(r₀⁻¹ • x₀) + r₀⁻¹ • z = r₀⁻¹ • (z - x₀) := by
      rw [smul_sub, sub_eq_neg_add]
    have harg2 : x₀ + r₀ • (r₀⁻¹ • (z - x₀)) = z := by
      rw [smul_inv_smul₀ hr₀_pos.ne', add_sub_cancel]
    rw [harg1, harg2] at hz
    exact hz
  have hsub_open : Metric.ball x₀ (r₀ / 2) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    linarith [dist_triangle z x₀ 0, show dist x₀ 0 = ‖x₀‖ from dist_zero_right x₀]
  have hu_locInt : LocallyIntegrableOn (W1p.value u) (Metric.ball x₀ (r₀ / 2)) volume :=
    (MeasureTheory.MemLp.integrableOn_of_subset (memLp_value_unitBall u) one_le_two
      hsub_open measure_ball_lt_top.ne).locallyIntegrableOn
  have heqOn := eqOn_preciseRepresentative_of_continuousOn
    Metric.isOpen_ball hu_locInt hu_ae_g hg_cont
  refine ⟨r₀ / 2, half_pos hr₀_pos, Kw.toNNReal * (r₀⁻¹).toNNReal ^ α,
    HolderOnWith.of_dist_le fun z₁ hz₁ z₂ hz₂ => ?_⟩
  rw [heqOn hz₁, heqOn hz₂]
  exact hg_holder.dist_le hz₁ hz₂

end AltPhillipsHelpers

/-! ### Alt--Phillips Hölder Regularity Corollaries -/

/-- **Interior $C^{0,\alpha}$ regularity for $\lambda$-Alt--Phillips minimizers.** For `d ≥ 1`,
`γ ∈ (0, 1)`, and `α ∈ (0, 1)`, there exists a uniform constant `C > 0` depending only on `d`, `γ`,
and `α` such that for any `λ ∈ [0, 1]` and any minimizer `u ∈ W^{1,2}(B_1)` of
`perturbedDirichletEnergy (fun _ z => (max z 0) ^ γ) λ B_1`, the precise representative `u*`
satisfies `|u* x| ≤ (C / 2) * (1 + ‖u‖_{L²(B_1)})` and
`[u*]_{α, closedBall 0 (1 / 2)} ≤ (C / 2) * (1 + ‖u‖_{L²(B_1)})`, is continuous on `ball 0 1`,
agrees with `u` almost everywhere on `ball 0 1`, and is `α`-Hölder on every compact `S ⊆ ball 0 1`.
-/
theorem holder_cor_lambda {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
        IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
          (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          |preciseRepresentative volume (W1p.value u) x| ≤
            (C / 2) * (1 + ‖W1p.value u‖)) ∧
        HolderOnWith (Real.toNNReal ((C / 2) * (1 + ‖W1p.value u‖))) ⟨α, hα0.le⟩
          (preciseRepresentative volume (W1p.value u))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
        ContinuousOn (preciseRepresentative volume (W1p.value u))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
        (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
          preciseRepresentative volume (W1p.value u) ∧
        (∀ S : Set (EuclideanSpace ℝ (Fin d)), IsCompact S →
          S ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 →
          ∃ C_S : ℝ≥0, HolderOnWith C_S ⟨α, hα0.le⟩
            (preciseRepresentative volume (W1p.value u)) S) := by
  obtain ⟨C, hC, hhalf⟩ := holder_cor_lambda_closedBall_half hd hγ0 hγ1 hα0 hα1
  refine ⟨C, hC, fun {lam} hlam {u} hu_min => ?_⟩
  obtain ⟨hlinfty, hholder, hae⟩ := hhalf hlam hu_min
  have hloc : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ r > 0, ∃ L : ℝ≥0, HolderOnWith L ⟨α, hα0.le⟩
        (preciseRepresentative volume (W1p.value u)) (Metric.ball x r) := fun x hx =>
    holderOnWith_ball_local_of_altPhillips hd hγ0 hγ1 hα0 hα1 hlam hu_min hx
  have hcont : ContinuousOn (preciseRepresentative volume (W1p.value u))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    refine continuousOn_of_locally_continuousOn fun x hx => ?_
    obtain ⟨r, hr, L, hL⟩ := hloc x hx
    exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      (hL.continuousOn (Subtype.coe_lt_coe.1 hα0)).mono inter_subset_right⟩
  refine ⟨hlinfty, hholder, hcont, hae, fun S hS hS_sub => ?_⟩
  obtain ⟨δ, hδ, L, _, hthick, _⟩ :=
    hS.exists_holderOnWith_thickening_and_norm_le fun x hx => hloc x (hS_sub hx)
  exact ⟨L, hthick.mono (Metric.self_subset_thickening hδ S)⟩

/-- **Interior $C^{0,\alpha}_{\mathrm{loc}}(B_1)$ regularity for Alt--Phillips minimizers.** For
`d ≥ 1`, `γ ∈ (0, 1)`, and `α ∈ (0, 1)`, there exists `C > 0` depending only on `d`, `γ`, and `α`
such that for any minimizer `u ∈ W^{1,2}(B_1)` of the Alt--Phillips energy
`perturbedDirichletEnergy (fun _ z => (max z 0) ^ γ) 1 B_1`, the precise representative `u*`
satisfies `|u* x| ≤ (C / 2) * (1 + ‖u‖_{L²(B_1)})` and
`[u*]_{α, closedBall 0 (1 / 2)} ≤ (C / 2) * (1 + ‖u‖_{L²(B_1)})`, is continuous on `ball 0 1`,
agrees with `u` almost everywhere on `ball 0 1`, and is `α`-Hölder on every compact `S ⊆ ball 0 1`.
-/
theorem holder_cor {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
        IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) 1
          (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          |preciseRepresentative volume (W1p.value u) x| ≤
            (C / 2) * (1 + ‖W1p.value u‖)) ∧
        HolderOnWith (Real.toNNReal ((C / 2) * (1 + ‖W1p.value u‖))) ⟨α, hα0.le⟩
          (preciseRepresentative volume (W1p.value u))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
        ContinuousOn (preciseRepresentative volume (W1p.value u))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
        (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
          preciseRepresentative volume (W1p.value u) ∧
        (∀ S : Set (EuclideanSpace ℝ (Fin d)), IsCompact S →
          S ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 →
          ∃ C_S : ℝ≥0, HolderOnWith C_S ⟨α, hα0.le⟩
            (preciseRepresentative volume (W1p.value u)) S) := by
  obtain ⟨C, hC, hmain⟩ := holder_cor_lambda hd hγ0 hγ1 hα0 hα1
  exact ⟨C, hC, fun hu_min => hmain ⟨zero_le_one, le_rfl⟩ hu_min⟩

/-- **Local Hölder estimate on compactly contained closed balls for Alt--Phillips minimizers.**
For `d ≥ 1`, `γ ∈ (0, 1)`, and `α ∈ (0, 1)`, any minimizer `u ∈ W^{1,2}(B_1)` of the Alt--Phillips
energy has `α`-Hölder continuous precise representative on every closed ball
`closedBall x₀ r ⊆ ball 0 1`. -/
theorem holder_cor_closedBall {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    (hu_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) 1
      (unitBallOpens (EuclideanSpace ℝ (Fin d))) u)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hsub : Metric.closedBall x₀ r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ C_B : ℝ≥0, HolderOnWith C_B ⟨α, hα0.le⟩
      (preciseRepresentative volume (W1p.value u)) (Metric.closedBall x₀ r) := by
  obtain ⟨_, _, hmain⟩ := holder_cor hd hγ0 hγ1 hα0 hα1
  obtain ⟨_, _, _, _, hS⟩ := hmain hu_min
  exact hS (Metric.closedBall x₀ r) (isCompact_closedBall x₀ r) hsub

/-- **Full $C^{0,\alpha}(\overline{B_{1/2}})$ norm estimate for Alt--Phillips minimizers.** For
`d ≥ 1`, `γ ∈ (0, 1)`, and `α ∈ (0, 1)`, there exists `C > 0` depending only on `d`, `γ`, and `α`
such that any minimizer `u ∈ W^{1,2}(B_1)` of the Alt--Phillips energy satisfies
`|u* x| + dist (u* x) (u* y) / dist x y ^ α ≤ C * (1 + ‖u‖_{L²(B_1)})` for all distinct
`x, y ∈ closedBall 0 (1 / 2)`. -/
theorem holder_cor_norm {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
        IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) 1
          (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          |preciseRepresentative volume (W1p.value u) x| ≤ C * (1 + ‖W1p.value u‖)) ∧
        HolderOnWith (Real.toNNReal (C * (1 + ‖W1p.value u‖))) ⟨α, hα0.le⟩
          (preciseRepresentative volume (W1p.value u))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            x ≠ y →
              |preciseRepresentative volume (W1p.value u) x| +
                dist (preciseRepresentative volume (W1p.value u) x)
                  (preciseRepresentative volume (W1p.value u) y) /
                  dist x y ^ α ≤ C * (1 + ‖W1p.value u‖)) := by
  obtain ⟨C, hC, hmain⟩ := holder_cor hd hγ0 hγ1 hα0 hα1
  refine ⟨C, hC, fun {u} hu_min => ?_⟩
  obtain ⟨hlinfty, hholder, _, _, _⟩ := hmain hu_min
  have h1 : (C / 2) * (1 + ‖W1p.value u‖) ≤ C * (1 + ‖W1p.value u‖) := by
    nlinarith [norm_nonneg (W1p.value u)]
  refine ⟨fun x hx => (hlinfty x hx).trans h1,
    hholder.mono_const (Real.toNNReal_le_toNNReal h1), fun x hx y hy hxy => ?_⟩
  have hdist_le := hholder.dist_le hx hy
  rw [Real.coe_toNNReal _ (by positivity)] at hdist_le
  have hdist_le' : dist (preciseRepresentative volume (W1p.value u) x)
      (preciseRepresentative volume (W1p.value u) y) ≤
      (C / 2) * (1 + ‖W1p.value u‖) * dist x y ^ α := hdist_le
  have hrpow_pos : 0 < dist x y ^ α := Real.rpow_pos_of_pos (dist_pos.2 hxy) α
  have hquot : dist (preciseRepresentative volume (W1p.value u) x)
      (preciseRepresentative volume (W1p.value u) y) / dist x y ^ α ≤
      (C / 2) * (1 + ‖W1p.value u‖) :=
    (div_le_iff₀ hrpow_pos).2 hdist_le'
  linarith [hlinfty x hx]

end Papers.arxiv_2607_08685
