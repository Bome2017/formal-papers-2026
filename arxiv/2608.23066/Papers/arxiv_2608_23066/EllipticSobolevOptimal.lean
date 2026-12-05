module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Hui Huang, and Hicham
   Kouhkouh, "Convergence of Time-Discrete Finite-Particle Consensus-Based Optimization in Hilbert
   Spaces", arXiv:2608.23066 (2026-08-24), https://arxiv.org/abs/2608.23066.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2608_23066.Consensus
public import Papers.arxiv_2608_23066.EllipticSobolev
public import Papers.arxiv_2608_23066.Regularity
public import Papers.arxiv_2608_23066.SpectralControl

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Sobolev Weak Equation, Optimality, Regularity, and CBO Stability for Example 3

Part 2 of the Sobolev Hilbert-space formalization of Section 5.3 (Example 3: Elliptic Energy with
Mixed Boundary Conditions) building on `Papers/arxiv_2608_23066/EllipticSobolev.lean`: coercivity
and boundedness of `sobolevEllipticBilinear`, the weak variational identity via 2D polyhedral
Sobolev facet integration by parts, unique global optimality `u_exact = argmin_{v ∈ H} J(v)` over
all of `MixedEllipticSobolev`, `C^{1,1}` regularity for Assumption 4.1-(1), linear independence
and exact dimension `36` of the half-period 2D Fourier sine Galerkin subspace in `H`, off-diagonal
stiffness coupling `-14 / 9 ≠ 0`, and Example 3 Hilbert-space CBO stability.

## Main declarations

* **Coercivity, boundedness, weak variational equation, and global optimality over `H`**:
  `Papers.arxiv_2608_23066.norm_sq_le_sobolevEllipticBilinear_self`,
  `Papers.arxiv_2608_23066.abs_sobolevEllipticBilinear_le`,
  `Papers.arxiv_2608_23066.sobolevEllipticBilinear_manufacturedSol_eq_load`,
  `Papers.arxiv_2608_23066.sobolevEllipticEnergy_sub_manufacturedSol`,
  `Papers.arxiv_2608_23066.half_norm_sub_sq_le_sobolevEllipticEnergy_sub`,
  `Papers.arxiv_2608_23066.sobolevEllipticEnergy_manufacturedSol_le`,
  `Papers.arxiv_2608_23066.forall_sobolevEllipticEnergy_le_iff_eq_manufacturedSol`.
* **Hilbert-space `C^{1,1}` regularity, 36-mode Galerkin subspace, and Example 3 CBO stability**:
  `Papers.arxiv_2608_23066.sobolevEllipticFirstVariation`,
  `Papers.arxiv_2608_23066.sobolevEllipticGrad`,
  `Papers.arxiv_2608_23066.sobolevEllipticEnergy_sub_eq`,
  `Papers.arxiv_2608_23066.hasFDerivAt_sobolevEllipticEnergy`,
  `Papers.arxiv_2608_23066.inner_sobolevEllipticGrad_sub_ge`,
  `Papers.arxiv_2608_23066.isOneSidedLipschitzGrad_sobolevEllipticGrad`,
  `Papers.arxiv_2608_23066.hasQuadUpperBound_sobolevEllipticEnergy`,
  `Papers.arxiv_2608_23066.contDiff_one_sobolevEllipticEnergy`,
  `Papers.arxiv_2608_23066.halfPeriodSineSobolevMode`,
  `Papers.arxiv_2608_23066.sobolevEllipticGalerkinSubspace`,
  `Papers.arxiv_2608_23066.linearIndependent_halfPeriodSineSobolevMode`,
  `Papers.arxiv_2608_23066.finrank_sobolevEllipticGalerkinSubspace`,
  `Papers.arxiv_2608_23066.manufacturedSolSobolev_mem_span_halfPeriodSineSobolevMode`,
  `Papers.arxiv_2608_23066.isLeast_sobolevEllipticEnergy_galerkinSubspace`,
  `Papers.arxiv_2608_23066.sobolevEllipticBilinear_mode_one_one_three_one`,
  `Papers.arxiv_2608_23066.sobolevGalerkinOrthonormal`,
  `Papers.arxiv_2608_23066.example3_cbo_stability`.

## Source correspondence

Read against `main.tex` Section 5.3:
* Lines 1245–1250: `sobolevEllipticBilinear_manufacturedSol_eq_load`.
* Lines 1251–1283: `sobolevEllipticEnergy_sub_manufacturedSol`,
  `half_norm_sub_sq_le_sobolevEllipticEnergy_sub`, `sobolevEllipticEnergy_manufacturedSol_le`,
  `forall_sobolevEllipticEnergy_le_iff_eq_manufacturedSol`, `sobolevEllipticGrad`,
  `hasFDerivAt_sobolevEllipticEnergy`, `isOneSidedLipschitzGrad_sobolevEllipticGrad`,
  `hasQuadUpperBound_sobolevEllipticEnergy`, `contDiff_one_sobolevEllipticEnergy`.
* Lines 1284–1297: `halfPeriodSineSobolevMode`, `sobolevEllipticGalerkinSubspace`,
  `linearIndependent_halfPeriodSineSobolevMode`, `finrank_sobolevEllipticGalerkinSubspace`,
  `manufacturedSolSobolev_mem_span_halfPeriodSineSobolevMode`,
  `isLeast_sobolevEllipticEnergy_galerkinSubspace`,
  `sobolevEllipticBilinear_mode_one_one_three_one`, `example3_cbo_stability`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2608_23066

noncomputable section

/-! ### Weak variational equation and unique global optimality over `MixedEllipticSobolev` -/

private def bilinearIntegrand (u w : MixedEllipticSobolev) (x : Euclid2) : ℝ :=
  (1 + x 0 + x 1) * ⟪TauCeti.W1p.gradient u.1 x, TauCeti.W1p.gradient w.1 x⟫_ℝ +
    TauCeti.W1p.value u.1 x * TauCeti.W1p.value w.1 x

private lemma integrable_bilinearIntegrand (u w : MixedEllipticSobolev) :
    Integrable (bilinearIntegrand u w) (volume.restrict (unitSquareOpens : Set Euclid2)) := by
  have hg := L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.gradient u.1) (TauCeti.W1p.gradient w.1)
  have hv : Integrable (fun x : Euclid2 ↦ TauCeti.W1p.value u.1 x * TauCeti.W1p.value w.1 x)
      (volume.restrict (unitSquareOpens : Set Euclid2)) :=
    (L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.value u.1) (TauCeti.W1p.value w.1)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
  have hc : Continuous (fun x : Euclid2 ↦ 1 + x 0 + x 1) :=
    (continuous_const.add (EuclideanSpace.proj (0 : Fin 2) : Euclid2 →L[ℝ] ℝ).continuous).add
      (EuclideanSpace.proj (1 : Fin 2) : Euclid2 →L[ℝ] ℝ).continuous
  refine (hg.bdd_mul hc.aestronglyMeasurable (c := 3) ?_).add hv
  filter_upwards [ae_restrict_mem unitSquareOpens.isOpen.measurableSet] with x hx
  rw [SetLike.mem_coe, mem_unitSquareOpens] at hx
  rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + x 0 + x 1)]; linarith

private lemma sobolevEllipticBilinear_add_right (u v w : MixedEllipticSobolev) :
    sobolevEllipticBilinear u (v + w) =
      sobolevEllipticBilinear u v + sobolevEllipticBilinear u w := by
  rw [sobolevEllipticBilinear_def, sobolevEllipticBilinear_def, sobolevEllipticBilinear_def]
  change (∫ x in (unitSquareOpens : Set Euclid2), bilinearIntegrand u (v + w) x) =
    (∫ x in (unitSquareOpens : Set Euclid2), bilinearIntegrand u v x) +
      ∫ x in (unitSquareOpens : Set Euclid2), bilinearIntegrand u w x
  rw [← integral_add (integrable_bilinearIntegrand u v) (integrable_bilinearIntegrand u w)]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_add_ae v.1 w.1,
    Lp.coeFn_add (TauCeti.W1p.gradient v.1) (TauCeti.W1p.gradient w.1)] with x hval hgrad
  have hgrad_x : TauCeti.W1p.gradient (v + w).1 x =
      TauCeti.W1p.gradient v.1 x + TauCeti.W1p.gradient w.1 x := by
    rw [Submodule.coe_add, TauCeti.W1p.gradient_add]; exact hgrad
  have hval_x : TauCeti.W1p.value (v + w).1 x =
      TauCeti.W1p.value v.1 x + TauCeti.W1p.value w.1 x := Submodule.coe_add v w ▸ hval
  dsimp only [bilinearIntegrand, Pi.add_apply] at hgrad_x hval_x ⊢
  rw [hgrad_x, hval_x, inner_add_right]; ring

private lemma sobolevEllipticBilinear_smul_right (c : ℝ) (u w : MixedEllipticSobolev) :
    sobolevEllipticBilinear u (c • w) = c * sobolevEllipticBilinear u w := by
  rw [sobolevEllipticBilinear_def, sobolevEllipticBilinear_def, ← integral_const_mul]
  have hgsmul : TauCeti.W1p.gradient (c • w).1 = c • TauCeti.W1p.gradient w.1 := by
    rw [Submodule.coe_smul_of_tower, ← TauCeti.W1p.gradientL_apply, map_smul,
      TauCeti.W1p.gradientL_apply]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_smul_ae c w.1,
    Lp.coeFn_smul c (TauCeti.W1p.gradient w.1)] with x hval hgrad
  have hgrad_x : TauCeti.W1p.gradient (c • w).1 x = c • TauCeti.W1p.gradient w.1 x :=
    hgsmul ▸ hgrad
  have hval_x : TauCeti.W1p.value (c • w).1 x = c * TauCeti.W1p.value w.1 x :=
    Submodule.coe_smul_of_tower c w ▸ hval
  rw [hgrad_x, hval_x, real_inner_smul_right]; ring

private lemma sobolevEllipticBilinear_add_left (u v w : MixedEllipticSobolev) :
    sobolevEllipticBilinear (u + v) w =
      sobolevEllipticBilinear u w + sobolevEllipticBilinear v w := by
  rw [sobolevEllipticBilinear_comm (u + v) w, sobolevEllipticBilinear_add_right,
    sobolevEllipticBilinear_comm w u, sobolevEllipticBilinear_comm w v]

private lemma sobolevEllipticBilinear_smul_left (c : ℝ) (u w : MixedEllipticSobolev) :
    sobolevEllipticBilinear (c • u) w = c * sobolevEllipticBilinear u w := by
  rw [sobolevEllipticBilinear_comm (c • u) w, sobolevEllipticBilinear_smul_right,
    sobolevEllipticBilinear_comm w u]

private lemma sobolevEllipticBilinear_sub_right (u v w : MixedEllipticSobolev) :
    sobolevEllipticBilinear u (v - w) =
      sobolevEllipticBilinear u v - sobolevEllipticBilinear u w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ w, sobolevEllipticBilinear_add_right,
    sobolevEllipticBilinear_smul_right]; ring

private lemma sobolevEllipticBilinear_sub_left (u v w : MixedEllipticSobolev) :
    sobolevEllipticBilinear (u - v) w =
      sobolevEllipticBilinear u w - sobolevEllipticBilinear v w := by
  rw [sobolevEllipticBilinear_comm (u - v) w, sobolevEllipticBilinear_sub_right,
    sobolevEllipticBilinear_comm w u, sobolevEllipticBilinear_comm w v]

/-- Coercivity lower bound `‖u‖ ^ 2 ≤ sobolevEllipticBilinear u u` on `MixedEllipticSobolev`. -/
theorem norm_sq_le_sobolevEllipticBilinear_self (u : MixedEllipticSobolev) :
    ‖u‖ ^ 2 ≤ sobolevEllipticBilinear u u := by
  have hint_g : Integrable (fun x : Euclid2 ↦ ‖TauCeti.W1p.gradient u.1 x‖ ^ 2)
      (volume.restrict (unitSquareOpens : Set Euclid2)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (TauCeti.W1p.gradient u.1)).norm.integrable_sq
  have hint_v : Integrable (fun x : Euclid2 ↦ (TauCeti.W1p.value u.1 x) ^ 2)
      (volume.restrict (unitSquareOpens : Set Euclid2)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (TauCeti.W1p.value u.1)).integrable_sq
  rw [← Submodule.norm_coe, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq, add_comm, ← integral_add hint_g hint_v,
    sobolevEllipticBilinear_def]
  refine integral_mono_ae (hint_g.add hint_v) (integrable_bilinearIntegrand u u) ?_
  filter_upwards [ae_restrict_mem unitSquareOpens.isOpen.measurableSet] with x hx
  rw [SetLike.mem_coe, mem_unitSquareOpens] at hx; rw [real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖TauCeti.W1p.gradient u.1 x‖]

private lemma sobolevEllipticBilinear_self_le (u : MixedEllipticSobolev) :
    sobolevEllipticBilinear u u ≤ 3 * ‖u‖ ^ 2 := by
  have hnorm : 3 * ‖u‖ ^ 2 =
      3 * (∫ x in (unitSquareOpens : Set Euclid2), ‖TauCeti.W1p.gradient u.1 x‖ ^ 2) +
        3 * ∫ x in (unitSquareOpens : Set Euclid2), (TauCeti.W1p.value u.1 x) ^ 2 := by
    rw [← Submodule.norm_coe, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      TauCeti.W1p.integral_value_sq_eq_norm_value_sq]; ring
  have hint_g : Integrable (fun x : Euclid2 ↦ 3 * ‖TauCeti.W1p.gradient u.1 x‖ ^ 2)
      (volume.restrict (unitSquareOpens : Set Euclid2)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      ((Lp.memLp (TauCeti.W1p.gradient u.1)).norm.integrable_sq).const_mul 3
  have hint_v : Integrable (fun x : Euclid2 ↦ 3 * (TauCeti.W1p.value u.1 x) ^ 2)
      (volume.restrict (unitSquareOpens : Set Euclid2)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      ((Lp.memLp (TauCeti.W1p.value u.1)).integrable_sq).const_mul 3
  rw [hnorm, ← integral_const_mul, ← integral_const_mul, ← integral_add hint_g hint_v,
    sobolevEllipticBilinear_def]
  refine integral_mono_ae (integrable_bilinearIntegrand u u) (hint_g.add hint_v) ?_
  filter_upwards [ae_restrict_mem unitSquareOpens.isOpen.measurableSet] with x hx
  rw [SetLike.mem_coe, mem_unitSquareOpens] at hx; rw [real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖TauCeti.W1p.gradient u.1 x‖, sq_nonneg (TauCeti.W1p.value u.1 x)]

/-- Boundedness `|sobolevEllipticBilinear u w| ≤ 3 * ‖u‖ * ‖w‖` on `MixedEllipticSobolev`. -/
theorem abs_sobolevEllipticBilinear_le (u w : MixedEllipticSobolev) :
    |sobolevEllipticBilinear u w| ≤ 3 * ‖u‖ * ‖w‖ := by
  by_cases hu : ‖u‖ = 0
  · rw [norm_eq_zero.mp hu, ← zero_smul ℝ u, sobolevEllipticBilinear_smul_left]; simp
  by_cases hw : ‖w‖ = 0
  · rw [norm_eq_zero.mp hw, ← zero_smul ℝ w, sobolevEllipticBilinear_smul_right]; simp
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
  let u' : MixedEllipticSobolev := (1 / ‖u‖) • u; let w' : MixedEllipticSobolev := (1 / ‖w‖) • w
  have hu'_n : ‖u'‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hu]
  have hw'_n : ‖w'‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hw]
  have hbu : sobolevEllipticBilinear u' u' ≤ 3 := by
    simpa [hu'_n] using sobolevEllipticBilinear_self_le u'
  have hbw : sobolevEllipticBilinear w' w' ≤ 3 := by
    simpa [hw'_n] using sobolevEllipticBilinear_self_le w'
  have hsub_nn := (sq_nonneg _).trans (norm_sq_le_sobolevEllipticBilinear_self (u' - w'))
  have hadd_nn := (sq_nonneg _).trans (norm_sq_le_sobolevEllipticBilinear_self (u' + w'))
  rw [sobolevEllipticBilinear_sub_left, sobolevEllipticBilinear_sub_right,
    sobolevEllipticBilinear_sub_right, sobolevEllipticBilinear_comm w' u'] at hsub_nn
  rw [sobolevEllipticBilinear_add_left, sobolevEllipticBilinear_add_right,
    sobolevEllipticBilinear_add_right, sobolevEllipticBilinear_comm w' u'] at hadd_nn
  have habs_unit : |sobolevEllipticBilinear u' w'| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hscale : sobolevEllipticBilinear u' w' =
      (1 / (‖u‖ * ‖w‖)) * sobolevEllipticBilinear u w := by
    dsimp only [u', w']
    rw [sobolevEllipticBilinear_smul_left, sobolevEllipticBilinear_smul_right]; ring
  rw [hscale, abs_mul, abs_of_pos (by positivity : 0 < 1 / (‖u‖ * ‖w‖))] at habs_unit
  have hmul := mul_le_mul_of_nonneg_left habs_unit (mul_pos hu_pos hw_pos).le
  have hne : ‖u‖ * ‖w‖ ≠ 0 := (mul_pos hu_pos hw_pos).ne'
  calc |sobolevEllipticBilinear u w|
      = (‖u‖ * ‖w‖) * ((1 / (‖u‖ * ‖w‖)) * |sobolevEllipticBilinear u w|) := by field_simp [hne]
    _ ≤ (‖u‖ * ‖w‖) * 3 := hmul
    _ = 3 * ‖u‖ * ‖w‖ := by ring

private lemma hasDerivAt_cos_pi_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s)) (-Real.pi * Real.sin (Real.pi * t)) t :=
  ((Real.hasDerivAt_cos (Real.pi * t)).comp t
    ((hasDerivAt_id t).const_mul Real.pi)).congr_deriv (by ring)

private lemma setIntegral_hausdorff_finrank_eq_one (S : Set Euclid2) (G : Euclid2 → ℝ) :
    (∫ x in S, G x ∂μHE[Module.finrank ℝ Euclid2 - 1]) = ∫ x in S, G x ∂μHE[1] := by
  rw [show Module.finrank ℝ Euclid2 - 1 = 1 from by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1; simp]

private def weakFluxX (x : Euclid2) : ℝ :=
  (1 + x 0 + x 1) * (Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1))
private def weakFluxY (x : Euclid2) : ℝ :=
  (1 + x 0 + x 1) * (Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1))
private lemma contDiff_coord0 : ContDiff ℝ 1 (fun x : Euclid2 ↦ x 0) :=
  (EuclideanSpace.proj (0 : Fin 2) : Euclid2 →L[ℝ] ℝ).contDiff
private lemma contDiff_coord1 : ContDiff ℝ 1 (fun x : Euclid2 ↦ x 1) :=
  (EuclideanSpace.proj (1 : Fin 2) : Euclid2 →L[ℝ] ℝ).contDiff

private lemma contDiff_weakFluxX : ContDiff ℝ 1 weakFluxX :=
  ((contDiff_const.add contDiff_coord0).add contDiff_coord1).mul
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_coord0))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_coord1)))

private lemma contDiff_weakFluxY : ContDiff ℝ 1 weakFluxY :=
  ((contDiff_const.add contDiff_coord0).add contDiff_coord1).mul
    ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_coord0))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_coord1)))

private lemma fderiv_weakFluxX (x : Euclid2) :
    fderiv ℝ weakFluxX x (EuclideanSpace.single 0 1) =
      Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) -
        Real.pi ^ 2 * (1 + x 0 + x 1) * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by
  let v₀ : Euclid2 := EuclideanSpace.single 0 1; let v₁ : Euclid2 := EuclideanSpace.single 1 1
  let γ : ℝ → Euclid2 := fun t ↦ t • v₀ + x 1 • v₁
  have hγx : γ (x 0) = x := by ext i; fin_cases i <;> simp [γ, v₀, v₁]
  have hγ : HasDerivAt γ v₀ (x 0) :=
    (((hasDerivAt_id' (x 0)).smul_const v₀).add_const (x 1 • v₁)).congr_deriv (one_smul ℝ v₀)
  have hcomp :=
    (contDiff_weakFluxX.differentiable one_ne_zero (γ (x 0))).hasFDerivAt.comp_hasDerivAt (x 0) hγ
  rw [hγx] at hcomp; refine hcomp.unique ?_
  rw [show weakFluxX ∘ γ = fun t : ℝ ↦
      ((1 + x 1) + t) * ((Real.pi * Real.sin (Real.pi * x 1)) * Real.cos (Real.pi * t)) from
    by ext t; simp [weakFluxX, γ, v₀, v₁]; ring]
  exact (((hasDerivAt_id' (x 0)).const_add (1 + x 1)).mul
    ((hasDerivAt_cos_pi_mul (x 0)).const_mul
      (Real.pi * Real.sin (Real.pi * x 1)))).congr_deriv (by ring)

private lemma fderiv_weakFluxY (x : Euclid2) :
    fderiv ℝ weakFluxY x (EuclideanSpace.single 1 1) =
      Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) -
        Real.pi ^ 2 * (1 + x 0 + x 1) * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by
  let v₀ : Euclid2 := EuclideanSpace.single 0 1; let v₁ : Euclid2 := EuclideanSpace.single 1 1
  let γ : ℝ → Euclid2 := fun t ↦ x 0 • v₀ + t • v₁
  have hγx : γ (x 1) = x := by ext i; fin_cases i <;> simp [γ, v₀, v₁]
  have hγ : HasDerivAt γ v₁ (x 1) :=
    (((hasDerivAt_id' (x 1)).smul_const v₁).const_add (x 0 • v₀)).congr_deriv (one_smul ℝ v₁)
  have hcomp :=
    (contDiff_weakFluxY.differentiable one_ne_zero (γ (x 1))).hasFDerivAt.comp_hasDerivAt (x 1) hγ
  rw [hγx] at hcomp; refine hcomp.unique ?_
  rw [show weakFluxY ∘ γ = fun t : ℝ ↦
      ((1 + x 0) + t) * ((Real.pi * Real.sin (Real.pi * x 0)) * Real.cos (Real.pi * t)) from
    by ext t; simp [weakFluxY, γ, v₀, v₁]]
  exact (((hasDerivAt_id' (x 1)).const_add (1 + x 0)).mul
    ((hasDerivAt_cos_pi_mul (x 1)).const_mul
      (Real.pi * Real.sin (Real.pi * x 0)))).congr_deriv (by ring)

private lemma setIntegral_dirichletFacet_eq_zero (w : MixedEllipticSobolev) (k : Fin 2)
    (χ : Euclid2 → ℝ) :
    (∫ x in unitSquareFacet (Sum.inr k), χ x * unitSquareFacetTrace (Sum.inr k) w.1 x
      ∂μHE[Module.finrank ℝ Euclid2 - 1]) = 0 := by
  have h0 : unitSquareFacetTrace (Sum.inr k) w.1 = 0 := by
    fin_cases k
    · exact (mem_mixedDirichletSubmodule_iff.1 w.2).1
    · exact (mem_mixedDirichletSubmodule_iff.1 w.2).2
  have hae : (fun x : Euclid2 ↦ χ x * unitSquareFacetTrace (Sum.inr k) w.1 x) =ᵐ[
      (μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2).restrict
        (unitSquareFacet (Sum.inr k))] fun _ ↦ 0 := by
    rw [h0]
    filter_upwards [Lp.coeFn_zero ℝ 2
      ((μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2).restrict
        (unitSquareFacet (Sum.inr k)))] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  rw [integral_congr_ae hae, integral_zero]

private lemma ibp_single_dirichletZero (k : Fin 2) {χ : Euclid2 → ℝ} (hχ : ContDiff ℝ 1 χ)
    (w : MixedEllipticSobolev) :
    (∫ x in (unitSquareOpens : Set Euclid2),
        (fderiv ℝ χ x (EuclideanSpace.single k 1) * TauCeti.W1p.value w.1 x +
          χ x * ⟪(EuclideanSpace.single k 1 : Euclid2), TauCeti.W1p.gradient w.1 x⟫_ℝ)) =
      ∫ x in unitSquareFacet (Sum.inl k),
        χ x * unitSquareFacetTrace (Sum.inl k) w.1 x ∂μHE[1] := by
  let T (i : Fin 2 ⊕ Fin 2) : ℝ := ∫ x in unitSquareFacet i,
    χ x * unitSquareFacetTrace i w.1 x ∂μHE[Module.finrank ℝ Euclid2 - 1]
  have hibp : (∫ x in (unitSquareOpens : Set Euclid2),
      (fderiv ℝ χ x (EuclideanSpace.single k 1) * TauCeti.W1p.value w.1 x +
        χ x * ⟪(EuclideanSpace.single k 1 : Euclid2), TauCeti.W1p.gradient w.1 x⟫_ℝ)) =
      ∑ i : Fin 2 ⊕ Fin 2,
        ⟪(EuclideanSpace.single k 1 : Euclid2), TauCeti.unitCubeNormal 2 i⟫_ℝ * T i := by
    have h0 := TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
      (p := 2) ENNReal.ofNat_ne_top (TauCeti.norm_unitCubeNormal 2)
      (TauCeti.pairwise_ne_unitCubeNormal 2)
      (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).2 w.1 hχ
      (EuclideanSpace.single k 1)
    simp only [T, unitSquareOpens_def, TauCeti.coe_openPolyhedronOpens, unitSquareFacet_def,
      unitSquareFacetTrace_def] at h0 ⊢
    exact h0
  have hT0 : T (Sum.inr 0) = 0 := setIntegral_dirichletFacet_eq_zero w 0 χ
  have hT1 : T (Sum.inr 1) = 0 := setIntegral_dirichletFacet_eq_zero w 1 χ
  have hsum : (∑ i : Fin 2 ⊕ Fin 2,
      ⟪(EuclideanSpace.single k 1 : Euclid2), TauCeti.unitCubeNormal 2 i⟫_ℝ * T i) =
      T (Sum.inl k) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two, hT0, hT1, mul_zero, mul_zero,
      add_zero, add_zero,
      show TauCeti.unitCubeNormal 2 (Sum.inl 0) = EuclideanSpace.single 0 1 from rfl,
      show TauCeti.unitCubeNormal 2 (Sum.inl 1) = EuclideanSpace.single 1 1 from rfl]
    fin_cases k <;> simp [EuclideanSpace.inner_single_right]
  rw [hibp, hsum]; dsimp only [T]; exact setIntegral_hausdorff_finrank_eq_one _ _

private lemma weakFluxX_ibp (w : MixedEllipticSobolev) :
    (∫ x in (unitSquareOpens : Set Euclid2),
        (fderiv ℝ weakFluxX x (EuclideanSpace.single 0 1) * TauCeti.W1p.value w.1 x +
          weakFluxX x * ⟪(EuclideanSpace.single 0 1 : Euclid2), TauCeti.W1p.gradient w.1 x⟫_ℝ)) =
      ∫ x in unitSquareFacet (Sum.inl 0),
        neumannFluxRight (x 1) * unitSquareFacetTrace (Sum.inl 0) w.1 x ∂μHE[1] := by
  rw [ibp_single_dirichletZero 0 contDiff_weakFluxX w]
  refine setIntegral_congr_fun (TauCeti.measurableSet_polyhedronFacet _ _ (Sum.inl 0))
    fun x hx ↦ congrArg (· * unitSquareFacetTrace (Sum.inl 0) w.1 x) ?_
  rw [weakFluxX, (mem_unitSquareFacet_inl_zero.1 hx).1, neumannFluxRight_def, mul_one,
    Real.cos_pi]; ring

private lemma weakFluxY_ibp (w : MixedEllipticSobolev) :
    (∫ x in (unitSquareOpens : Set Euclid2),
        (fderiv ℝ weakFluxY x (EuclideanSpace.single 1 1) * TauCeti.W1p.value w.1 x +
          weakFluxY x * ⟪(EuclideanSpace.single 1 1 : Euclid2), TauCeti.W1p.gradient w.1 x⟫_ℝ)) =
      ∫ x in unitSquareFacet (Sum.inl 1),
        neumannFluxTop (x 0) * unitSquareFacetTrace (Sum.inl 1) w.1 x ∂μHE[1] := by
  rw [ibp_single_dirichletZero 1 contDiff_weakFluxY w]
  refine setIntegral_congr_fun (TauCeti.measurableSet_polyhedronFacet _ _ (Sum.inl 1))
    fun x hx ↦ congrArg (· * unitSquareFacetTrace (Sum.inl 1) w.1 x) ?_
  rw [weakFluxY, (mem_unitSquareFacet_inl_one.1 hx).2, neumannFluxTop_def, mul_one,
    Real.cos_pi]; ring

private lemma integrable_bdd_mul_unitSquare {φ ψ : Euclid2 → ℝ} (hφ : Continuous φ)
    (hψ : Integrable ψ (volume.restrict (unitSquareOpens : Set Euclid2))) :
    Integrable (fun x ↦ φ x * ψ x) (volume.restrict (unitSquareOpens : Set Euclid2)) := by
  have hK := (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).2.isCompact_closure
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  refine hψ.bdd_mul hφ.aestronglyMeasurable (c := M) ?_
  filter_upwards [ae_restrict_mem unitSquareOpens.isOpen.measurableSet] with x hx
  exact hM x (subset_closure hx)

private lemma weak_form_pointwise_identity (x0 x1 sx cx sy cy val gx gy : ℝ) :
    (1 + x0 + x1) * ((Real.pi * cx * sy) * gx + (Real.pi * sx * cy) * gy) + (sx * sy) * val =
      (2 * Real.pi ^ 2 * (1 + x0 + x1) * sx * sy - Real.pi * cx * sy - Real.pi * sx * cy +
          sx * sy) * val +
        ((Real.pi * cx * sy - Real.pi ^ 2 * (1 + x0 + x1) * sx * sy) * val +
          ((1 + x0 + x1) * (Real.pi * cx * sy)) * gx) +
        ((Real.pi * sx * cy - Real.pi ^ 2 * (1 + x0 + x1) * sx * sy) * val +
          ((1 + x0 + x1) * (Real.pi * sx * cy)) * gy) := by ring

/-- Weak variational equation in `MixedEllipticSobolev`: for every test function
`w ∈ MixedEllipticSobolev`, Sobolev facet integration by parts yields
`sobolevEllipticBilinear manufacturedSolSobolev w = sobolevEllipticLoad w`. -/
theorem sobolevEllipticBilinear_manufacturedSol_eq_load (w : MixedEllipticSobolev) :
    sobolevEllipticBilinear manufacturedSolSobolev w = sobolevEllipticLoad w := by
  have hK := (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).2.isCompact_closure
  have _ : IsFiniteMeasure (volume.restrict (unitSquareOpens : Set Euclid2)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) hK.measure_lt_top⟩
  have hv_int := (Lp.memLp (TauCeti.W1p.value w.1)).integrable one_le_two
  let IS : Euclid2 → ℝ := fun x ↦ manufacturedSource (euclidToPair x) * TauCeti.W1p.value w.1 x
  let I₀ : Euclid2 → ℝ := fun x ↦
    fderiv ℝ weakFluxX x (EuclideanSpace.single 0 1) * TauCeti.W1p.value w.1 x +
      weakFluxX x * ⟪(EuclideanSpace.single 0 1 : Euclid2), TauCeti.W1p.gradient w.1 x⟫_ℝ
  let I₁ : Euclid2 → ℝ := fun x ↦
    fderiv ℝ weakFluxY x (EuclideanSpace.single 1 1) * TauCeti.W1p.value w.1 x +
      weakFluxY x * ⟪(EuclideanSpace.single 1 1 : Euclid2), TauCeti.W1p.gradient w.1 x⟫_ℝ
  have hI₀_int : Integrable I₀ (volume.restrict (unitSquareOpens : Set Euclid2)) :=
    (integrable_bdd_mul_unitSquare
      ((contDiff_weakFluxX.continuous_fderiv one_ne_zero).clm_apply continuous_const) hv_int).add
      (integrable_bdd_mul_unitSquare contDiff_weakFluxX.continuous
        (((Lp.memLp (TauCeti.W1p.gradient w.1)).const_inner _).integrable one_le_two))
  have hI₁_int : Integrable I₁ (volume.restrict (unitSquareOpens : Set Euclid2)) :=
    (integrable_bdd_mul_unitSquare
      ((contDiff_weakFluxY.continuous_fderiv one_ne_zero).clm_apply continuous_const) hv_int).add
      (integrable_bdd_mul_unitSquare contDiff_weakFluxY.continuous
        (((Lp.memLp (TauCeti.W1p.gradient w.1)).const_inner _).integrable one_le_two))
  have hIS_int : Integrable IS (volume.restrict (unitSquareOpens : Set Euclid2)) :=
    integrable_bdd_mul_unitSquare
      ((contDiff_manufacturedSource (n := 0)).continuous.comp continuous_euclidToPair) hv_int
  have hae_sum : bilinearIntegrand manufacturedSolSobolev w =ᵐ[
      volume.restrict (unitSquareOpens : Set Euclid2)] fun x ↦ IS x + I₀ x + I₁ x := by
    filter_upwards [value_liftAdmissibleToSobolev_ae manufacturedSol
        isAdmissibleEllipticTest_manufacturedSol,
      gradient_liftAdmissibleToSobolev_ae manufacturedSol
        isAdmissibleEllipticTest_manufacturedSol] with x hval hgrad
    have hgrad_u : TauCeti.W1p.gradient manufacturedSolSobolev.1 x =
        (Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)) •
            (EuclideanSpace.single 0 1 : Euclid2) +
          (Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1)) •
            (EuclideanSpace.single 1 1 : Euclid2) := by
      rw [manufacturedSolSobolev_def, hgrad, euclidGradVec_def, euclidToPair_apply,
        partialX_manufacturedSol, partialY_manufacturedSol]
    have hgrad_in : ⟪TauCeti.W1p.gradient manufacturedSolSobolev.1 x,
        TauCeti.W1p.gradient w.1 x⟫_ℝ =
        (Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)) *
            ⟪(EuclideanSpace.single 0 1 : Euclid2), TauCeti.W1p.gradient w.1 x⟫_ℝ +
          (Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1)) *
            ⟪(EuclideanSpace.single 1 1 : Euclid2), TauCeti.W1p.gradient w.1 x⟫_ℝ := by
      rw [hgrad_u, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hval_u : TauCeti.W1p.value manufacturedSolSobolev.1 x =
        Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by
      rw [manufacturedSolSobolev_def, hval, Function.comp_apply, euclidToPair_apply,
        manufacturedSol_def]
    have hsrc_x : manufacturedSource (euclidToPair x) =
        2 * Real.pi ^ 2 * (1 + x 0 + x 1) * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) -
          Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) -
          Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) +
          Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by
      rw [euclidToPair_apply, manufacturedSource_def]
    dsimp only [bilinearIntegrand, IS, I₀, I₁]
    rw [hgrad_in, hval_u, hsrc_x, fderiv_weakFluxX x, fderiv_weakFluxY x, weakFluxX, weakFluxY]
    exact weak_form_pointwise_identity (x 0) (x 1) (Real.sin (Real.pi * x 0))
      (Real.cos (Real.pi * x 0)) (Real.sin (Real.pi * x 1)) (Real.cos (Real.pi * x 1))
      (TauCeti.W1p.value w.1 x)
      ⟪(EuclideanSpace.single 0 1 : Euclid2), TauCeti.W1p.gradient w.1 x⟫_ℝ
      ⟪(EuclideanSpace.single 1 1 : Euclid2), TauCeti.W1p.gradient w.1 x⟫_ℝ
  have hsplit : (∫ x in (unitSquareOpens : Set Euclid2),
      bilinearIntegrand manufacturedSolSobolev w x) =
      ((∫ x in (unitSquareOpens : Set Euclid2), IS x) +
        ∫ x in (unitSquareOpens : Set Euclid2), I₀ x) +
        ∫ x in (unitSquareOpens : Set Euclid2), I₁ x :=
    (integral_congr_ae hae_sum).trans
      ((integral_add (hIS_int.add hI₀_int) hI₁_int).trans
        (congrArg (· + ∫ x in (unitSquareOpens : Set Euclid2), I₁ x)
          (integral_add hIS_int hI₀_int)))
  rw [sobolevEllipticBilinear_def]
  exact hsplit.trans
    (by dsimp only [IS, I₀, I₁]; rw [weakFluxX_ibp w, weakFluxY_ibp w, ← sobolevEllipticLoad_def])

private lemma sobolevEllipticLoad_add (u w : MixedEllipticSobolev) :
    sobolevEllipticLoad (u + w) = sobolevEllipticLoad u + sobolevEllipticLoad w := by
  rw [← sobolevEllipticBilinear_manufacturedSol_eq_load,
    ← sobolevEllipticBilinear_manufacturedSol_eq_load,
    ← sobolevEllipticBilinear_manufacturedSol_eq_load, sobolevEllipticBilinear_add_right]

private lemma sobolevEllipticLoad_smul (c : ℝ) (w : MixedEllipticSobolev) :
    sobolevEllipticLoad (c • w) = c * sobolevEllipticLoad w := by
  rw [← sobolevEllipticBilinear_manufacturedSol_eq_load,
    ← sobolevEllipticBilinear_manufacturedSol_eq_load, sobolevEllipticBilinear_smul_right]

private lemma sobolevEllipticLoad_sub (u w : MixedEllipticSobolev) :
    sobolevEllipticLoad (u - w) = sobolevEllipticLoad u - sobolevEllipticLoad w := by
  rw [← sobolevEllipticBilinear_manufacturedSol_eq_load,
    ← sobolevEllipticBilinear_manufacturedSol_eq_load,
    ← sobolevEllipticBilinear_manufacturedSol_eq_load, sobolevEllipticBilinear_sub_right]

/-- Exact quadratic excess energy identity on `MixedEllipticSobolev`: for every `v ∈ H`,
`J(v) - J(u_exact) = (1 / 2) a(v - u_exact, v - u_exact)`. -/
theorem sobolevEllipticEnergy_sub_manufacturedSol (v : MixedEllipticSobolev) :
    sobolevEllipticEnergy v - sobolevEllipticEnergy manufacturedSolSobolev =
      (1 / 2) *
        sobolevEllipticBilinear (v - manufacturedSolSobolev) (v - manufacturedSolSobolev) := by
  have hweak := sobolevEllipticBilinear_manufacturedSol_eq_load (v - manufacturedSolSobolev)
  rw [sobolevEllipticLoad_sub, sobolevEllipticBilinear_sub_right] at hweak
  rw [sobolevEllipticEnergy_def, sobolevEllipticEnergy_def, sobolevEllipticBilinear_sub_left,
    sobolevEllipticBilinear_sub_right, sobolevEllipticBilinear_sub_right,
    sobolevEllipticBilinear_comm v manufacturedSolSobolev]; linarith

/-- Quantitative Sobolev coercivity gap: for every `v ∈ MixedEllipticSobolev`,
`(1 / 2) * ‖v - manufacturedSolSobolev‖ ^ 2 ≤ J(v) - J(u_exact)`. -/
theorem half_norm_sub_sq_le_sobolevEllipticEnergy_sub (v : MixedEllipticSobolev) :
    (1 / 2) * ‖v - manufacturedSolSobolev‖ ^ 2 ≤
      sobolevEllipticEnergy v - sobolevEllipticEnergy manufacturedSolSobolev := by
  rw [sobolevEllipticEnergy_sub_manufacturedSol]
  linarith [norm_sq_le_sobolevEllipticBilinear_self (v - manufacturedSolSobolev)]

/-- Global optimality in `MixedEllipticSobolev`: `manufacturedSolSobolev` minimizes
`sobolevEllipticEnergy` over all `v ∈ MixedEllipticSobolev`. -/
theorem sobolevEllipticEnergy_manufacturedSol_le (v : MixedEllipticSobolev) :
    sobolevEllipticEnergy manufacturedSolSobolev ≤ sobolevEllipticEnergy v := by
  linarith [half_norm_sub_sq_le_sobolevEllipticEnergy_sub v,
    sq_nonneg ‖v - manufacturedSolSobolev‖]

/-- Unique global minimizer characterization: an element `v ∈ MixedEllipticSobolev` globally
minimizes `sobolevEllipticEnergy` if and only if `v = manufacturedSolSobolev`. -/
theorem forall_sobolevEllipticEnergy_le_iff_eq_manufacturedSol (v : MixedEllipticSobolev) :
    (∀ w : MixedEllipticSobolev, sobolevEllipticEnergy v ≤ sobolevEllipticEnergy w) ↔
      v = manufacturedSolSobolev := by
  refine ⟨fun hmin ↦ ?_, by rintro rfl w; exact sobolevEllipticEnergy_manufacturedSol_le w⟩
  have hsq : ‖v - manufacturedSolSobolev‖ ^ 2 ≤ 0 := by
    linarith [hmin manufacturedSolSobolev, half_norm_sub_sq_le_sobolevEllipticEnergy_sub v]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (v - manufacturedSolSobolev)]) (norm_nonneg _)))

/-! ### Hilbert-space `C^{1,1}` regularity, 36-mode Galerkin subspace, and CBO stability -/

/-- Continuous linear functional `w ↦ sobolevEllipticBilinear v w - sobolevEllipticLoad w` in
`StrongDual ℝ MixedEllipticSobolev` representing the first variation of
`sobolevEllipticEnergy`. -/
def sobolevEllipticFirstVariation (v : MixedEllipticSobolev) :
    StrongDual ℝ MixedEllipticSobolev :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ sobolevEllipticBilinear v w - sobolevEllipticLoad w
      map_add' := fun w₁ w₂ ↦ by
        rw [sobolevEllipticBilinear_add_right, sobolevEllipticLoad_add]; ring
      map_smul' := fun c w ↦ by
        rw [sobolevEllipticBilinear_smul_right, sobolevEllipticLoad_smul, RingHom.id_apply,
          smul_eq_mul]; ring }
    (3 * ‖v - manufacturedSolSobolev‖) fun w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sobolevEllipticBilinear_manufacturedSol_eq_load w, ← sobolevEllipticBilinear_sub_left,
        Real.norm_eq_abs]
      exact abs_sobolevEllipticBilinear_le (v - manufacturedSolSobolev) w

/-- Pointwise evaluation of `sobolevEllipticFirstVariation`. -/
@[simp, grind =] theorem sobolevEllipticFirstVariation_apply (v w : MixedEllipticSobolev) :
    sobolevEllipticFirstVariation v w = sobolevEllipticBilinear v w - sobolevEllipticLoad w := by
  rfl

/-- Hilbert-space Riesz gradient field `∇J : MixedEllipticSobolev → MixedEllipticSobolev` defined
via `(InnerProductSpace.toDual ℝ MixedEllipticSobolev).symm`. -/
def sobolevEllipticGrad (v : MixedEllipticSobolev) : MixedEllipticSobolev :=
  (InnerProductSpace.toDual ℝ MixedEllipticSobolev).symm (sobolevEllipticFirstVariation v)

/-- Defining formula for `sobolevEllipticGrad`. -/
theorem sobolevEllipticGrad_def (v : MixedEllipticSobolev) :
    sobolevEllipticGrad v =
      (InnerProductSpace.toDual ℝ MixedEllipticSobolev).symm
        (sobolevEllipticFirstVariation v) := by rfl

/-- Riesz inner-product characterization `⟪∇J(v), w⟫_ℝ = a(v, w) - ℓ(w)`. -/
theorem inner_sobolevEllipticGrad (v w : MixedEllipticSobolev) :
    ⟪sobolevEllipticGrad v, w⟫_ℝ = sobolevEllipticBilinear v w - sobolevEllipticLoad w := by
  rw [sobolevEllipticGrad_def, InnerProductSpace.toDual_symm_apply,
    sobolevEllipticFirstVariation_apply]

/-- First-order stationarity `∇J(u_exact) = 0` at `manufacturedSolSobolev`. -/
@[simp] theorem sobolevEllipticGrad_manufacturedSol :
    sobolevEllipticGrad manufacturedSolSobolev = 0 := by
  apply ext_inner_right ℝ; intro w
  rw [inner_sobolevEllipticGrad, inner_zero_left, sobolevEllipticBilinear_manufacturedSol_eq_load,
    sub_self]

/-- Exact second-order Taylor identity for `sobolevEllipticEnergy` on `MixedEllipticSobolev`. -/
theorem sobolevEllipticEnergy_sub_eq (u v : MixedEllipticSobolev) :
    sobolevEllipticEnergy v - sobolevEllipticEnergy u =
      ⟪sobolevEllipticGrad u, v - u⟫_ℝ + (1 / 2) * sobolevEllipticBilinear (v - u) (v - u) := by
  have hb : sobolevEllipticBilinear (v - u) (v - u) =
      sobolevEllipticBilinear v v - 2 * sobolevEllipticBilinear u v +
        sobolevEllipticBilinear u u := by
    rw [sobolevEllipticBilinear_sub_left, sobolevEllipticBilinear_sub_right,
      sobolevEllipticBilinear_sub_right, sobolevEllipticBilinear_comm v u]; ring
  rw [inner_sobolevEllipticGrad, sobolevEllipticBilinear_sub_right, sobolevEllipticLoad_sub,
    sobolevEllipticEnergy_def, sobolevEllipticEnergy_def, hb]; ring

/-- Global Fréchet differentiability of `sobolevEllipticEnergy` on `MixedEllipticSobolev` with
derivative `innerSL ℝ (sobolevEllipticGrad v)`. -/
theorem hasFDerivAt_sobolevEllipticEnergy (v : MixedEllipticSobolev) :
    HasFDerivAt sobolevEllipticEnergy (innerSL ℝ (sobolevEllipticGrad v)) v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have ho : (fun h : MixedEllipticSobolev ↦ ‖h‖ ^ 2) =o[𝓝 0] fun h ↦ h := by
    rw [Asymptotics.isLittleO_iff]; intro c hc; rw [Metric.eventually_nhds_iff]
    refine ⟨c, hc, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh; rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  refine (Asymptotics.IsBigO.of_bound (3 / 2)
    (Filter.Eventually.of_forall fun h ↦ ?_)).trans_isLittleO ho
  have htaylor := sobolevEllipticEnergy_sub_eq v (v + h); rw [add_sub_cancel_left] at htaylor
  have hrem : sobolevEllipticEnergy (v + h) - sobolevEllipticEnergy v -
      (innerSL ℝ (sobolevEllipticGrad v)) h = (1 / 2) * sobolevEllipticBilinear h h := by
    rw [innerSL_apply_apply]; linarith
  have hnn : 0 ≤ (1 / 2 : ℝ) * sobolevEllipticBilinear h h :=
    mul_nonneg (by positivity) ((sq_nonneg _).trans (norm_sq_le_sobolevEllipticBilinear_self h))
  rw [hrem, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖), abs_of_nonneg hnn]
  linarith [sobolevEllipticBilinear_self_le h]

/-- Uniform strong monotonicity `‖u - v‖ ^ 2 ≤ ⟪∇J(u) - ∇J(v), u - v⟫_ℝ` with constant `1` on
`MixedEllipticSobolev`. -/
theorem inner_sobolevEllipticGrad_sub_ge (u v : MixedEllipticSobolev) :
    ‖u - v‖ ^ 2 ≤ ⟪sobolevEllipticGrad u - sobolevEllipticGrad v, u - v⟫_ℝ := by
  rw [inner_sub_left, inner_sobolevEllipticGrad, inner_sobolevEllipticGrad,
    show (sobolevEllipticBilinear u (u - v) - sobolevEllipticLoad (u - v)) -
        (sobolevEllipticBilinear v (u - v) - sobolevEllipticLoad (u - v)) =
      sobolevEllipticBilinear u (u - v) - sobolevEllipticBilinear v (u - v) by ring,
    ← sobolevEllipticBilinear_sub_left]
  exact norm_sq_le_sobolevEllipticBilinear_self (u - v)

/-- One-sided Lipschitz gradient condition `IsOneSidedLipschitzGrad C` for `sobolevEllipticGrad`
and every `0 ≤ C`. -/
theorem isOneSidedLipschitzGrad_sobolevEllipticGrad {C : ℝ} (hC : 0 ≤ C) :
    IsOneSidedLipschitzGrad C sobolevEllipticGrad := by
  rw [isOneSidedLipschitzGrad_iff]; intro u v
  exact ((by nlinarith [sq_nonneg ‖u - v‖] : -C * ‖u - v‖ ^ 2 ≤ 0).trans (sq_nonneg _)).trans
    (inner_sobolevEllipticGrad_sub_ge u v)

/-- Global quadratic Taylor upper bound `HasQuadUpperBound 3` for `sobolevEllipticEnergy` on
`MixedEllipticSobolev`. -/
theorem hasQuadUpperBound_sobolevEllipticEnergy :
    HasQuadUpperBound 3 sobolevEllipticEnergy sobolevEllipticGrad := by
  rw [hasQuadUpperBound_iff]; intro u v; rw [sobolevEllipticEnergy_sub_eq u v]
  linarith [sobolevEllipticBilinear_self_le (v - u)]

/-- Continuous Fréchet differentiability `ContDiff ℝ 1 sobolevEllipticEnergy` on
`MixedEllipticSobolev`. -/
theorem contDiff_one_sobolevEllipticEnergy : ContDiff ℝ 1 sobolevEllipticEnergy :=
  contDiff_one_of_osl_of_quadUpperBound hasFDerivAt_sobolevEllipticEnergy
    (isOneSidedLipschitzGrad_sobolevEllipticGrad zero_le_one)
    hasQuadUpperBound_sobolevEllipticEnergy

/-- Lift of the `36` half-period 2D Fourier sine Galerkin modes `halfPeriodSineBasis` into
`MixedEllipticSobolev`. -/
def halfPeriodSineSobolevMode (kl : Fin 6 × Fin 6) : MixedEllipticSobolev :=
  liftAdmissibleToSobolev (halfPeriodSineBasis kl)
    (isAdmissibleEllipticTest_halfPeriodSineBasis kl)

/-- Defining formula for `halfPeriodSineSobolevMode`. -/
theorem halfPeriodSineSobolevMode_def (kl : Fin 6 × Fin 6) :
    halfPeriodSineSobolevMode kl =
      liftAdmissibleToSobolev (halfPeriodSineBasis kl)
        (isAdmissibleEllipticTest_halfPeriodSineBasis kl) := by rfl

/-- The `36`-dimensional Galerkin active subspace inside `MixedEllipticSobolev` spanned by
`halfPeriodSineSobolevMode`. -/
def sobolevEllipticGalerkinSubspace : Submodule ℝ MixedEllipticSobolev :=
  Submodule.span ℝ (Set.range halfPeriodSineSobolevMode)

/-- Defining formula for `sobolevEllipticGalerkinSubspace`. -/
theorem sobolevEllipticGalerkinSubspace_def :
    sobolevEllipticGalerkinSubspace = Submodule.span ℝ (Set.range halfPeriodSineSobolevMode) := by
  rfl

private def halfPeriodFreq (k : Fin 6) : ℝ := (((k : ℕ) : ℝ) + 1) * (Real.pi / 2)
private lemma halfPeriodFreq_pos (k : Fin 6) : 0 < halfPeriodFreq k := by
  unfold halfPeriodFreq; positivity [Real.pi_pos]

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f f' : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i t) t := by
  rw [show (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i from
    funext fun y ↦ (Finset.sum_apply y s f).symm]
  exact HasDerivAt.sum hf

private lemma sin_halfPeriod_linIndep_Ioo (s : Finset (Fin 6)) :
    ∀ b : Fin 6 → ℝ,
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑ k ∈ s, b k * Real.sin (halfPeriodFreq k * t) = 0) →
      ∀ k ∈ s, b k = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _ k hk; exact (Finset.notMem_empty k hk).elim
  | insert j s hj ih =>
    intro b hzero
    let g : ℝ → ℝ := fun t ↦ ∑ k ∈ insert j s, b k * Real.sin (halfPeriodFreq k * t)
    have hg1 : ∀ t : ℝ, HasDerivAt g
        (∑ k ∈ insert j s, (b k * halfPeriodFreq k) * Real.cos (halfPeriodFreq k * t)) t :=
      fun t ↦ hasDerivAt_finset_sum (insert j s) (f' := fun k y ↦
        (b k * halfPeriodFreq k) * Real.cos (halfPeriodFreq k * y)) fun k _ ↦
        (((Real.hasDerivAt_sin (halfPeriodFreq k * t)).comp t
          ((hasDerivAt_id t).const_mul (halfPeriodFreq k))).const_mul (b k)).congr_deriv (by ring)
    have hg2 : ∀ t : ℝ, HasDerivAt (deriv g)
        (∑ k ∈ insert j s, (-(b k * halfPeriodFreq k ^ 2)) * Real.sin (halfPeriodFreq k * t)) t :=
      fun t ↦ by
        rw [funext fun y ↦ (hg1 y).deriv]
        exact hasDerivAt_finset_sum (insert j s) (f' := fun k y ↦
          (-(b k * halfPeriodFreq k ^ 2)) * Real.sin (halfPeriodFreq k * y)) fun k _ ↦
          (((Real.hasDerivAt_cos (halfPeriodFreq k * t)).comp t
            ((hasDerivAt_id t).const_mul (halfPeriodFreq k))).const_mul
              (b k * halfPeriodFreq k)).congr_deriv (by ring)
    have hdd_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv g) t = 0 := fun t ht ↦ by
      have hev : g =ᶠ[𝓝 t] (0 : ℝ → ℝ) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy using hzero y hy
      have hd1 : deriv g =ᶠ[𝓝 t] (0 : ℝ → ℝ) := by
        filter_upwards [hev.deriv] with y hy; simpa using hy
      simpa using hd1.deriv_eq
    have hcomb : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ∑ k ∈ s, ((halfPeriodFreq j ^ 2 - halfPeriodFreq k ^ 2) * b k) *
          Real.sin (halfPeriodFreq k * t) = 0 := fun t ht ↦ by
      have h0 : (∑ k ∈ insert j s,
            (-(b k * halfPeriodFreq k ^ 2)) * Real.sin (halfPeriodFreq k * t)) +
          halfPeriodFreq j ^ 2 *
            (∑ k ∈ insert j s, b k * Real.sin (halfPeriodFreq k * t)) = 0 := by
        rw [← (hg2 t).deriv, hdd_zero t ht, hzero t ht]; ring
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_insert hj] at h0
      have hhead : (-(b j * halfPeriodFreq j ^ 2)) * Real.sin (halfPeriodFreq j * t) +
          halfPeriodFreq j ^ 2 * (b j * Real.sin (halfPeriodFreq j * t)) = 0 := by ring
      rw [hhead, zero_add] at h0; exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans h0
    have hbs : ∀ k ∈ s, b k = 0 := fun k hk ↦ by
      have hmul := ih (fun k ↦ (halfPeriodFreq j ^ 2 - halfPeriodFreq k ^ 2) * b k) hcomb k hk
      have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
      have hfreq_ne : halfPeriodFreq j ≠ halfPeriodFreq k := fun heq ↦ by
        unfold halfPeriodFreq at heq
        have hnat := mul_right_cancel₀ (div_ne_zero Real.pi_ne_zero two_ne_zero) heq
        exact hkj (Fin.ext (by exact_mod_cast (by linarith : (j : ℝ) = (k : ℝ)))).symm
      have hsq_ne : halfPeriodFreq j ^ 2 - halfPeriodFreq k ^ 2 ≠ 0 := fun hsub ↦
        hfreq_ne ((sq_eq_sq₀ (halfPeriodFreq_pos j).le (halfPeriodFreq_pos k).le).mp
          (sub_eq_zero.mp hsub))
      exact (mul_eq_zero.mp hmul).resolve_left hsq_ne
    have hbj : b j = 0 := by
      have hval := hzero (1 / 7) (by norm_num)
      rw [Finset.sum_insert hj,
        Finset.sum_eq_zero (fun k hk ↦ by rw [hbs k hk, zero_mul]), add_zero] at hval
      have hj_le : ((j : ℕ) : ℝ) + 1 ≤ 6 := by
        have hcast : ((j : ℕ) : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ j.2
        linarith
      have hsin_ne : Real.sin (halfPeriodFreq j * (1 / 7)) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos (halfPeriodFreq_pos j) (by norm_num))
          (by unfold halfPeriodFreq; nlinarith [Real.pi_pos, hj_le])).ne'
      exact (mul_eq_zero.mp hval).resolve_right hsin_ne
    intro k hk; rcases Finset.mem_insert.mp hk with rfl | hks
    · exact hbj
    · exact hbs k hks

private lemma liftAdmissibleToSobolev_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ × ℝ → ℝ) (hf : ∀ i, IsAdmissibleEllipticTest (f i)) :
    ∃ hsum : IsAdmissibleEllipticTest (∑ i ∈ s, f i),
      liftAdmissibleToSobolev (∑ i ∈ s, f i) hsum =
        ∑ i ∈ s, liftAdmissibleToSobolev (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨isAdmissibleEllipticTest_zero, by simpa using liftAdmissibleToSobolev_zero⟩
  | insert j s hj ih =>
    obtain ⟨hsum_s, heq_s⟩ := ih
    have hadm : IsAdmissibleEllipticTest (∑ i ∈ insert j s, f i) := by
      rw [Finset.sum_insert hj]; exact (hf j).add hsum_s
    refine ⟨hadm, (liftAdmissibleToSobolev_congr hadm ((hf j).add hsum_s)
      (fun p _ ↦ by simp [Finset.sum_insert hj])).trans ?_⟩
    rw [liftAdmissibleToSobolev_add (hf j) hsum_s, heq_s, Finset.sum_insert hj]

/-- Linear independence of the `36` lifted half-period sine modes `halfPeriodSineSobolevMode` in
`MixedEllipticSobolev`. -/
theorem linearIndependent_halfPeriodSineSobolevMode :
    LinearIndependent ℝ halfPeriodSineSobolevMode := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  obtain ⟨hsum_adm, hsum_eq⟩ := liftAdmissibleToSobolev_finset_sum Finset.univ
    (fun kl : Fin 6 × Fin 6 ↦ c kl • halfPeriodSineBasis kl)
    (fun kl ↦ (isAdmissibleEllipticTest_halfPeriodSineBasis kl).smul (c kl))
  let F : ℝ × ℝ → ℝ := ∑ kl : Fin 6 × Fin 6, c kl • halfPeriodSineBasis kl
  have hlift_zero : liftAdmissibleToSobolev F hsum_adm = 0 := by
    dsimp only [F]; rw [hsum_eq]; refine (Finset.sum_congr rfl fun kl _ ↦ ?_).trans hc
    rw [liftAdmissibleToSobolev_smul, halfPeriodSineSobolevMode_def]
  have hval_zero : TauCeti.W1p.value (liftAdmissibleToSobolev F hsum_adm).1 = 0 := by
    rw [hlift_zero, Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
  have hF_cont : Continuous F := (isAdmissibleEllipticTest_iff.mp hsum_adm).1.continuous
  have hae_euclid : (F ∘ euclidToPair) =ᵐ[volume.restrict (unitSquareOpens : Set Euclid2)] 0 :=
    (value_liftAdmissibleToSobolev_ae F hsum_adm).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hval_zero)
  have heq_open : Set.EqOn (F ∘ euclidToPair) 0 (unitSquareOpens : Set Euclid2) :=
    volume.eqOn_open_of_ae_eq hae_euclid unitSquareOpens.isOpen
      (hF_cont.comp continuous_euclidToPair).continuousOn continuousOn_const
  have hF_open : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, F (x, y) = 0 :=
    fun x hx y hy ↦ by
      let p : Euclid2 := x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1
      have hp : p ∈ (unitSquareOpens : Set Euclid2) :=
        mem_unitSquareOpens.mpr ⟨by simp [p, hx.1], by simp [p, hx.2],
          by simp [p, hy.1], by simp [p, hy.2]⟩
      simpa [p] using heq_open hp
  have h1d_y : ∀ k : Fin 6, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      ∑ l : Fin 6, c (k, l) * Real.sin (halfPeriodFreq l * y) = 0 := fun k y hy ↦ by
    refine sin_halfPeriod_linIndep_Ioo Finset.univ
      (fun k' ↦ ∑ l : Fin 6, c (k', l) * Real.sin (halfPeriodFreq l * y)) (fun x hx ↦ ?_) k
      (Finset.mem_univ k)
    have hFx := hF_open x hx y hy; dsimp only [F] at hFx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      halfPeriodSineBasis_apply] at hFx
    refine (Finset.sum_congr rfl fun k' _ ↦ ?_).trans hFx
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by unfold halfPeriodFreq; ring
  intro ⟨k, l⟩
  exact sin_halfPeriod_linIndep_Ioo Finset.univ (fun l' ↦ c (k, l')) (h1d_y k) l
    (Finset.mem_univ l)

/-- Exact dimension `finrank ℝ sobolevEllipticGalerkinSubspace = 36` in `MixedEllipticSobolev`. -/
theorem finrank_sobolevEllipticGalerkinSubspace :
    Module.finrank ℝ sobolevEllipticGalerkinSubspace = 36 := by
  rw [sobolevEllipticGalerkinSubspace_def,
    finrank_span_eq_card linearIndependent_halfPeriodSineSobolevMode]; decide

/-- Exact mode identity `halfPeriodSineSobolevMode (1, 1) = manufacturedSolSobolev`. -/
theorem halfPeriodSineSobolevMode_one_one :
    halfPeriodSineSobolevMode (⟨1, by decide⟩, ⟨1, by decide⟩) = manufacturedSolSobolev := by
  rw [halfPeriodSineSobolevMode_def, manufacturedSolSobolev_def]
  exact liftAdmissibleToSobolev_congr _ _ fun p _ ↦ congrFun halfPeriodSineBasis_one_one p

/-- Zero Galerkin spatial truncation error: `manufacturedSolSobolev` belongs to
`Submodule.span ℝ (Set.range halfPeriodSineSobolevMode)`. -/
theorem manufacturedSolSobolev_mem_span_halfPeriodSineSobolevMode :
    manufacturedSolSobolev ∈ Submodule.span ℝ (Set.range halfPeriodSineSobolevMode) := by
  rw [← halfPeriodSineSobolevMode_one_one]
  exact Submodule.subset_span ⟨(⟨1, by decide⟩, ⟨1, by decide⟩), rfl⟩

/-- Exact equality of the Galerkin active-subspace minimum and the global Sobolev minimum. -/
theorem isLeast_sobolevEllipticEnergy_galerkinSubspace :
    IsLeast
      (sobolevEllipticEnergy '' (sobolevEllipticGalerkinSubspace : Set MixedEllipticSobolev))
      (sobolevEllipticEnergy manufacturedSolSobolev) :=
  ⟨⟨manufacturedSolSobolev, manufacturedSolSobolev_mem_span_halfPeriodSineSobolevMode, rfl⟩,
    by rintro _ ⟨v, _, rfl⟩; exact sobolevEllipticEnergy_manufacturedSol_le v⟩

/-- Explicit off-diagonal Sobolev stiffness coupling
`sobolevEllipticBilinear (halfPeriodSineSobolevMode (1, 1)) (halfPeriodSineSobolevMode (3, 1)) =
-14 / 9`. -/
theorem sobolevEllipticBilinear_mode_one_one_three_one :
    sobolevEllipticBilinear (halfPeriodSineSobolevMode (⟨1, by decide⟩, ⟨1, by decide⟩))
      (halfPeriodSineSobolevMode (⟨3, by decide⟩, ⟨1, by decide⟩)) = -14 / 9 := by
  rw [halfPeriodSineSobolevMode_def, halfPeriodSineSobolevMode_def,
    sobolevEllipticBilinear_liftAdmissibleToSobolev, ellipticBilinear_mode_one_one_three_one]

/-- Non-vanishing off-diagonal coupling `-14 / 9 ≠ 0` between distinct Sobolev Galerkin modes. -/
theorem sobolevEllipticBilinear_mode_one_one_three_one_ne_zero :
    sobolevEllipticBilinear (halfPeriodSineSobolevMode (⟨1, by decide⟩, ⟨1, by decide⟩))
      (halfPeriodSineSobolevMode (⟨3, by decide⟩, ⟨1, by decide⟩)) ≠ 0 := by
  rw [sobolevEllipticBilinear_mode_one_one_three_one]; norm_num

private lemma finiteDimensional_sobolevEllipticGalerkinSubspace :
    FiniteDimensional ℝ sobolevEllipticGalerkinSubspace :=
  FiniteDimensional.of_finrank_pos (by rw [finrank_sobolevEllipticGalerkinSubspace]; norm_num)

/-- Orthonormal Hilbert basis `Fin 36 → MixedEllipticSobolev` of `sobolevEllipticGalerkinSubspace`
for the `36`-mode Hilbert CBO dynamics. -/
def sobolevGalerkinOrthonormal : Fin 36 → MixedEllipticSobolev :=
  let _ := finiteDimensional_sobolevEllipticGalerkinSubspace
  fun m ↦ sobolevEllipticGalerkinSubspace.subtypeₗᵢ
    ((stdOrthonormalBasis ℝ sobolevEllipticGalerkinSubspace).reindex
      (finCongr finrank_sobolevEllipticGalerkinSubspace) m)

/-- Exact `H¹`-orthonormality of `sobolevGalerkinOrthonormal` in `MixedEllipticSobolev`. -/
theorem orthonormal_sobolevGalerkinOrthonormal : Orthonormal ℝ sobolevGalerkinOrthonormal := by
  let _ := finiteDimensional_sobolevEllipticGalerkinSubspace
  exact ((stdOrthonormalBasis ℝ sobolevEllipticGalerkinSubspace).reindex
    (finCongr finrank_sobolevEllipticGalerkinSubspace)).orthonormal.comp_linearIsometry
    sobolevEllipticGalerkinSubspace.subtypeₗᵢ

/-- The CBO `activeSubspace` spanned by `sobolevGalerkinOrthonormal` coincides with
`sobolevEllipticGalerkinSubspace` (hence contains `manufacturedSolSobolev`). -/
theorem activeSubspace_sobolevGalerkinOrthonormal_eq :
    activeSubspace sobolevGalerkinOrthonormal = sobolevEllipticGalerkinSubspace := by
  let _ := finiteDimensional_sobolevEllipticGalerkinSubspace
  let B := (stdOrthonormalBasis ℝ sobolevEllipticGalerkinSubspace).reindex
    (finCongr finrank_sobolevEllipticGalerkinSubspace)
  have hrange : Set.range sobolevGalerkinOrthonormal =
      sobolevEllipticGalerkinSubspace.subtype '' Set.range B := by
    ext x; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]; rfl
  rw [activeSubspace_def, hrange, ← Submodule.map_span, ← B.coe_toBasis, B.toBasis.span_eq,
    Submodule.map_top, Submodule.range_subtype]

/-- Parameter stability (`M = 36`, `lam = 1`, `σ = 1 / 10`, `h = 1 / 100`, `β_m = 1 / m²` via
`traceClassEigenvalues 36`) for discrete Hilbert CBO on `MixedEllipticSobolev`, with
`manufacturedSolSobolev` inside `activeSubspace sobolevGalerkinOrthonormal`. -/
theorem example3_cbo_stability :
    (1 / 10 : ℝ) ^ 2 * truncatedTrace (traceClassEigenvalues 36) < 2 * (1 : ℝ) ∧
      (0 : ℝ) < 1 / 100 ∧
      (1 / 100 : ℝ) <
        (2 * (1 : ℝ) - (1 / 10 : ℝ) ^ 2 * truncatedTrace (traceClassEigenvalues 36)) /
          (1 : ℝ) ^ 2 ∧
      0 < consensusRate 1 (1 / 10) (1 / 100) (traceClassEigenvalues 36) ∧
      1 - (1 / 100 : ℝ) * consensusRate 1 (1 / 10) (1 / 100) (traceClassEigenvalues 36) < 1 ∧
      Orthonormal ℝ sobolevGalerkinOrthonormal ∧
      manufacturedSolSobolev ∈ activeSubspace sobolevGalerkinOrthonormal := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := traceClass_stability_example2 36
  refine ⟨h1, h2, h3, h4, h5, orthonormal_sobolevGalerkinOrthonormal, ?_⟩
  rw [activeSubspace_sobolevGalerkinOrthonormal_eq, sobolevEllipticGalerkinSubspace_def]
  exact manufacturedSolSobolev_mem_span_halfPeriodSineSobolevMode

end

end Papers.arxiv_2608_23066
