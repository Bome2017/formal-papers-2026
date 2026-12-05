module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Bampouras, "Failure of
   Nehari's Theorem for Multiplicative Hankel Forms in Schatten Classes II", arXiv:2610.06728v1,
   https://arxiv.org/abs/2610.06728v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06728.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Monoid
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Auxiliary Integral Estimates for Multiplicative Hankel Forms

This module formalizes the Section 2 auxiliary integral estimates for Konstantinos Bampouras,
*Failure of Nehari's Theorem for Multiplicative Hankel Forms in Schatten Classes II*
(`arXiv:2610.06728`):

1. Product-torus block factorization `integral_blockProd` and moments of the block-product test
   function `bampourasF` (`integral_bampourasL_norm_sq`, `integral_bampourasF_norm_sq`,
   `integral_bampourasF_norm_rpow`).
2. Rotation invariance of `torusHaar` and the integral representation
   `integral_bampourasFt_norm_eq` expressing $\|F_t\|_{L^1}$ in terms of $D_\eta$.
3. Global bound $|D_\eta(u)| \le |\eta| u^2$ (`abs_bampourasD_le`) and small-$u$ bound
   $|D_\eta(u)| \le 12 \eta^2 u^4$ (`abs_bampourasD_le_of_le`) via the holomorphic square root
   on the disk of radius $177/250 > 1/\sqrt{2}$.
4. Integrability and Mellin upper bounds (`integrableOn_bampourasD_div`,
   `integrableOn_mellinRhs_and_integral_le`, `integral_Ioi_bampourasD_eq`,
   `bampourasI_mul_moment_le`).
5. Cauchy--Schwarz lower bound for $D_\eta$ (`bampourasD_ge`, `integral_Ioc_bampourasD_ge`) and
   strict positivity of $I_\kappa(\eta)$ for small $\eta > 0$ (`bampourasI_ge`,
   `exists_eta_bampourasI_pos`).

## Source correspondence

- `TorusSchatten.tex` (`arXiv:2610.06728`, Section 2,
  lines 162–256).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2610_06728

/-! ### 1. Block Factorization and Moments on Product Tori -/

private def blockCurry (m N : ℕ) :
    (Fin m × Fin N → Circle) →* (Fin m → (Fin N → Circle)) where
  toFun z j r := z (j, r)
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma continuous_blockCurry (m N : ℕ) : Continuous (blockCurry m N) :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _

private def blockCurryHomeomorph (m N : ℕ) :
    (Fin m × Fin N → Circle) ≃ₜ (Fin m → (Fin N → Circle)) where
  toFun := blockCurry m N; invFun y p := y p.1 p.2; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_blockCurry m N
  continuous_invFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)

private theorem measurePi_torusHaar_eq_haarProb (m N : ℕ) :
    Measure.pi (fun _ : Fin m ↦ torusHaar (Fin N)) =
      TauCeti.haarProb (Fin m → (Fin N → Circle)) := by
  let μ' : Measure (Fin m → (Fin N → Circle)) := Measure.pi (fun _ : Fin m ↦ torusHaar (Fin N))
  let ν : Measure (Fin m → (Fin N → Circle)) := TauCeti.haarProb (Fin m → (Fin N → Circle))
  have heq := Measure.isMulLeftInvariant_eq_smul μ' ν
  have h1 : (1 : ℝ≥0∞) = (Measure.haarScalarFactor μ' ν : ℝ≥0∞) := by
    calc (1 : ℝ≥0∞) = μ' univ := measure_univ.symm
      _ = (Measure.haarScalarFactor μ' ν • ν) univ := by rw [← heq]
      _ = (Measure.haarScalarFactor μ' ν : ℝ≥0∞) := by
          simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, measure_univ, mul_one]
  change μ' = ν; rw [heq, ENNReal.coe_eq_one.mp h1.symm, one_smul]

private theorem measurePreserving_blockCurry (m N : ℕ) :
    MeasurePreserving (blockCurry m N) (torusHaar (Fin m × Fin N))
      (Measure.pi (fun _ : Fin m ↦ torusHaar (Fin N))) := by
  rw [measurePi_torusHaar_eq_haarProb m N]
  exact MonoidHom.measurePreserving (continuous_blockCurry m N)
    (fun y ↦ ⟨fun p ↦ y p.1 p.2, rfl⟩) (by simp)

/-- Factoring an integral of a block product over $\mathbb{T}^{mN}$ into the $m$-th power of the
single-block integral over $\mathbb{T}^N$. -/
theorem integral_blockProd (m N : ℕ) (g : (Fin N → Circle) → ℝ) :
    ∫ z : Fin m × Fin N → Circle, ∏ j : Fin m, g (fun r ↦ z (j, r)) ∂torusHaar (Fin m × Fin N) =
      (∫ w : Fin N → Circle, g w ∂torusHaar (Fin N)) ^ m := by
  have hcomp := (measurePreserving_blockCurry m N).integral_comp
    (blockCurryHomeomorph m N).measurableEmbedding (fun y : Fin m → _ ↦ ∏ j : Fin m, g (y j))
  have hpi := MeasureTheory.integral_fintype_prod_eq_pow g (μ := torusHaar (Fin N)) (ι := Fin m)
  simp only [Fintype.card_fin] at hpi; exact hcomp.trans hpi

/-- Normalization $\int_{\mathbb{T}^N} |L|^2\,dm_N = 1$ for $N \ge 1$. -/
theorem integral_bampourasL_norm_sq {N : ℕ} (hN : 1 ≤ N) :
    ∫ w : Fin N → Circle, ‖bampourasL N w‖ ^ 2 ∂torusHaar (Fin N) = 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  let χ : Fin N → Fin N → PontryaginDual (Fin N → Circle) := fun r s ↦
    torusChar (Finsupp.single r (1 : ℤ) - Finsupp.single s (1 : ℤ))
  have hsq : ∀ w : Fin N → Circle, ‖bampourasL N w‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ r : Fin N, ∑ s : Fin N, ((χ r s w : Circle) : ℂ).re := fun w ↦ by
    rw [bampourasL_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt hNpos.le, div_eq_inv_mul]; congr 1
    have hns : ‖∑ r : Fin N, (w r : ℂ)‖ ^ 2 =
        (star (∑ r : Fin N, (w r : ℂ)) * ∑ s : Fin N, (w s : ℂ)).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        Complex.normSq_eq_conj_mul_self, Complex.star_def]
    have hre : ∀ r s : Fin N, (star (w r : ℂ) * (w s : ℂ)).re =
        ((χ s r w : Circle) : ℂ).re := fun r s ↦ by
      simp only [χ]; rw [sub_eq_add_neg, ← Finsupp.single_neg, torusChar_add,
        PontryaginDual.mul_apply, torusChar_apply, torusChar_apply,
        Finsupp.prod_single_index (zpow_zero _), Finsupp.prod_single_index (zpow_zero _),
        zpow_one, zpow_neg_one, Circle.coe_mul, Circle.coe_inv_eq_conj, ← Complex.star_def,
        mul_comm]
    rw [hns, star_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum, Complex.re_sum, hre]
    exact Finset.sum_comm
  have hc : ∀ r s : Fin N, Integrable (fun w : Fin N → Circle ↦ (χ r s w : ℂ))
      (torusHaar (Fin N)) := fun r s ↦
    ((PontryaginDual.toContinuousMap _).continuous.congr
      fun w ↦ PontryaginDual.toContinuousMap_apply _ w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hterm : ∀ r s : Fin N, (∫ w : Fin N → Circle, ((χ r s w : Circle) : ℂ).re
      ∂torusHaar (Fin N)) = if r = s then 1 else 0 := fun r s ↦ by
    simp_rw [← RCLike.re_to_complex]; rw [integral_re (hc r s)]
    classical
    rw [PontryaginDual.integral_eq_ite]
    by_cases hrs : r = s
    · subst hrs; simp [χ]
    · have hne : χ r s ≠ 1 := fun h1 ↦ by
        have hv := congrArg (fun f : Fin N →₀ ℤ ↦ f r)
          (torusChar_injective (Fin N) (h1.trans (torusChar_zero (Fin N)).symm))
        simp [hrs] at hv
      simp [hrs, hne]
  have hint : ∀ r s : Fin N, Integrable (fun w : Fin N → Circle ↦ ((χ r s w : Circle) : ℂ).re)
      (torusHaar (Fin N)) := fun r s ↦ (hc r s).re
  simp_rw [hsq]
  rw [integral_const_mul,
    integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint r s]
  simp_rw [integral_finsetSum _ fun s _ ↦ hint _ s, hterm]; simp [hNpos.ne']

/-- Normalization $\int_{\mathbb{T}^{mN}} |F|^2\,dm_{mN} = 1$ for $N \ge 1$. -/
theorem integral_bampourasF_norm_sq {m N : ℕ} (hN : 1 ≤ N) :
    ∫ z : Fin m × Fin N → Circle, ‖bampourasF m N z‖ ^ 2 ∂torusHaar (Fin m × Fin N) = 1 := by
  have hprod : ∀ z : Fin m × Fin N → Circle, ‖bampourasF m N z‖ ^ 2 =
      ∏ j : Fin m, (fun w : Fin N → Circle ↦ ‖bampourasL N w‖ ^ 2) (fun r ↦ z (j, r)) :=
    fun z ↦ by rw [bampourasF_def, norm_prod, Finset.prod_pow]
  simp_rw [hprod]
  rw [integral_blockProd m N (fun w ↦ ‖bampourasL N w‖ ^ 2), integral_bampourasL_norm_sq hN,
    one_pow]

/-- Block-product factorization of the $\kappa$-th moment
$\int_{\mathbb{T}^{mN}} |F|^\kappa\,dm_{mN} = (\int_{\mathbb{T}^N} |L|^\kappa\,dm_N)^m$. -/
theorem integral_bampourasF_norm_rpow (m N : ℕ) (κ : ℝ) :
    ∫ z : Fin m × Fin N → Circle, ‖bampourasF m N z‖ ^ κ ∂torusHaar (Fin m × Fin N) =
      (∫ w : Fin N → Circle, ‖bampourasL N w‖ ^ κ ∂torusHaar (Fin N)) ^ m := by
  have hprod : ∀ z : Fin m × Fin N → Circle, ‖bampourasF m N z‖ ^ κ =
      ∏ j : Fin m, (fun w : Fin N → Circle ↦ ‖bampourasL N w‖ ^ κ) (fun r ↦ z (j, r)) :=
    fun z ↦ by
      rw [bampourasF_def, norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ ↦ norm_nonneg _)]
  simp_rw [hprod]; exact integral_blockProd m N (fun w ↦ ‖bampourasL N w‖ ^ κ)

/-! ### 2. Circle Averages and Representation of $\|F_t\|_{L^1}$ -/

private lemma continuous_coe_circle : Continuous (fun ζ : Circle ↦ (ζ : ℂ)) :=
  continuous_subtype_val

private lemma integrable_circle {E : Type*} [NormedAddCommGroup E] {f : Circle → E}
    (hf : Continuous f) : Integrable f (TauCeti.haarProb Circle) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_torus {ι E : Type*} [Countable ι] [NormedAddCommGroup E]
    {f : (ι → Circle) → E} (hf : Continuous f) : Integrable f (torusHaar ι) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section CircleAverages

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem measurePreserving_toCircle_haarAddCircle :
    MeasurePreserving (AddCircle.toCircle : AddCircle (2 * Real.pi) → Circle)
      AddCircle.haarAddCircle (TauCeti.haarProb Circle) := by
  let e : Multiplicative (AddCircle (2 * Real.pi)) →* Circle :=
    AddCircle.toCircle_addChar.toMonoidHom
  have he : MeasurePreserving e (TauCeti.haarProb (Multiplicative (AddCircle (2 * Real.pi))))
      (TauCeti.haarProb Circle) := MonoidHom.measurePreserving AddCircle.continuous_toCircle
    (fun z ↦ by
      obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (T := 2 * Real.pi)
        Real.two_pi_pos.ne').surjective z
      exact ⟨Multiplicative.ofAdd θ, (AddCircle.homeomorphCircle_apply _ θ).symm.trans hθ⟩)
    (by simp)
  exact he.comp (TauCeti.measurePreserving_ofAdd_haarAddCircle (T := 2 * Real.pi))

private theorem integral_circle_apply_eq_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (c : ℂ) (R : ℝ) :
    ∫ ζ : Circle, f ((R : ℂ) * (ζ : ℂ) + c) ∂TauCeti.haarProb Circle =
      Real.circleAverage f c R := by
  have hmeas : MeasurableEmbedding (AddCircle.toCircle : AddCircle (2 * Real.pi) → Circle) := by
    convert (AddCircle.homeomorphCircle (T := 2 * Real.pi)
      Real.two_pi_pos.ne').measurableEmbedding using 1
    funext θ; exact (AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne' θ).symm
  rw [← (measurePreserving_toCircle_haarAddCircle.integral_comp hmeas
    (fun ζ : Circle ↦ f ((R : ℂ) * (ζ : ℂ) + c)))]
  exact AddCircle.integral_haarAddCircle_comp_toCircle f c R

end CircleAverages

private theorem integral_circle_coe_eq_zero :
    ∫ ζ : Circle, (ζ : ℂ) ∂TauCeti.haarProb Circle = 0 := by
  have hrot := MeasureTheory.integral_mul_left_eq_self (μ := TauCeti.haarProb Circle)
    (fun ζ : Circle ↦ (ζ : ℂ)) (-1 : Circle)
  have hneg : ∫ ζ : Circle, ((-1 : Circle) * ζ : ℂ) ∂TauCeti.haarProb Circle =
      -∫ ζ : Circle, (ζ : ℂ) ∂TauCeti.haarProb Circle := by
    rw [show (fun ζ : Circle ↦ ((-1 : Circle) * ζ : ℂ)) = fun ζ : Circle ↦ -(ζ : ℂ) from
      funext fun ζ ↦ by simp, integral_neg]
  exact (mul_eq_zero.mp (by linear_combination hrot.symm.trans hneg :
    (2 : ℂ) * ∫ ζ : Circle, (ζ : ℂ) ∂TauCeti.haarProb Circle = 0)).resolve_left two_ne_zero

private theorem integral_circle_coe_re_eq_zero :
    ∫ ζ : Circle, (ζ : ℂ).re ∂TauCeti.haarProb Circle = 0 := by
  simp_rw [← RCLike.re_to_complex]; rw [integral_re (integrable_circle continuous_coe_circle),
    integral_circle_coe_eq_zero, RCLike.re_to_complex, Complex.zero_re]

private theorem integral_circle_one_add_mul_norm_sq (u : ℝ) :
    ∫ ζ : Circle, ‖1 + (u : ℂ) * (ζ : ℂ)‖ ^ 2 ∂TauCeti.haarProb Circle = 1 + u ^ 2 := by
  have hpw : ∀ ζ : Circle, ‖1 + (u : ℂ) * (ζ : ℂ)‖ ^ 2 = 1 + u ^ 2 + 2 * u * (ζ : ℂ).re :=
    fun ζ ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one, Complex.normSq_mul,
        Complex.normSq_ofReal, Circle.normSq_coe, mul_one]
      simp only [one_mul, zero_mul, sub_zero, map_mul, Complex.conj_ofReal, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
  simp_rw [hpw]
  have hre_int : Integrable (fun ζ : Circle ↦ (ζ : ℂ).re) (TauCeti.haarProb Circle) :=
    integrable_circle (Complex.continuous_re.comp continuous_coe_circle)
  rw [integral_add (integrable_const _) (hre_int.const_mul _), integral_const_mul,
    integral_circle_coe_re_eq_zero, mul_zero, add_zero, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]

private theorem integral_circle_mul_diffContOnCl_eq_zero {u : ℝ} (hu : 0 ≤ u) {h : ℂ → ℂ}
    (hh : DiffContOnCl ℂ h (Metric.ball 0 u)) :
    ∫ ζ : Circle, (ζ : ℂ) * h ((u : ℂ) * (ζ : ℂ)) ∂TauCeti.haarProb Circle = 0 := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp only [Complex.ofReal_zero, zero_mul]
    rw [integral_mul_const, integral_circle_coe_eq_zero, zero_mul]
  · have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    rw [show (fun ζ : Circle ↦ (ζ : ℂ) * h ((u : ℂ) * (ζ : ℂ))) = fun ζ : Circle ↦ (u : ℂ)⁻¹ *
        (((u : ℂ) * (ζ : ℂ) + 0) * h ((u : ℂ) * (ζ : ℂ) + 0)) from funext fun ζ ↦ by
        rw [add_zero]; field_simp [huC], integral_const_mul,
      integral_circle_apply_eq_circleAverage (fun w ↦ w * h w) 0 u,
      Real.circleAverage_eq_circleIntegral hu_pos.ne']
    have hci : (∮ w in C(0, u), (w - 0)⁻¹ • (w * h w)) = ∮ w in C(0, u), h w :=
      circleIntegral.integral_congr hu_pos.le fun w hw ↦ by
        have hw0 : w ≠ 0 := fun h0 ↦ by
          rw [h0, Metric.mem_sphere, dist_zero_right, norm_zero] at hw; linarith
        rw [sub_zero, smul_eq_mul, inv_mul_cancel_left₀ hw0]
    rw [hci, hh.circleIntegral_eq_zero hu_pos.le, smul_zero, mul_zero]

/-- Continuity of the auxiliary circle-average function $D_\eta$. -/
theorem continuous_bampourasD (η : ℝ) : Continuous (bampourasD η) := by
  rw [show bampourasD η = fun u : ℝ ↦ 1 + u ^ 2 - ∫ ζ : Circle,
      ‖(1 + (u : ℂ) * (ζ : ℂ)) ^ 2 - (η : ℂ) * (u : ℂ) ^ 2 * (ζ : ℂ) ^ 2‖
      ∂TauCeti.haarProb Circle from funext (bampourasD_def η)]
  refine (continuous_const.add (continuous_pow 2)).sub ?_; rw [continuous_iff_continuousAt]
  intro u₀
  let C : ℝ := (1 + (|u₀| + 1)) ^ 2 + |η| * (|u₀| + 1) ^ 2
  refine MeasureTheory.continuousAt_of_dominated
    (F := fun (u : ℝ) (ζ : Circle) ↦
      ‖(1 + (u : ℂ) * (ζ : ℂ)) ^ 2 - (η : ℂ) * (u : ℂ) ^ 2 * (ζ : ℂ) ^ 2‖)
    (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
  · exact Eventually.of_forall fun u ↦ Continuous.aestronglyMeasurable (by fun_prop)
  · refine eventually_of_mem (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu ↦
      Eventually.of_forall fun ζ ↦ ?_
    have hdist : |u - u₀| < 1 := Real.dist_eq u u₀ ▸ Metric.mem_ball.mp hu
    have hub : |u| ≤ |u₀| + 1 := by
      linarith [show |u| ≤ |u - u₀| + |u₀| by simpa using abs_add_le (u - u₀) u₀]
    have h1u : ‖1 + (u : ℂ) * (ζ : ℂ)‖ ≤ 1 + (|u₀| + 1) := (norm_add_le _ _).trans (by
      rw [norm_one, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs]
      linarith)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_pow]; gcongr
    · simp only [norm_mul, norm_pow, Complex.norm_real, Circle.norm_coe, one_pow, mul_one,
        Real.norm_eq_abs]; gcongr
  · exact Eventually.of_forall fun ζ ↦ Continuous.continuousAt (by fun_prop)

/-- Vanishing at zero: $D_\eta(0) = 0$. -/
@[simp] theorem bampourasD_zero (η : ℝ) : bampourasD η 0 = 0 := by rw [bampourasD_def]; simp

/-- Even symmetry: $D_\eta(-u) = D_\eta(u)$. -/
@[simp] theorem bampourasD_neg (η u : ℝ) : bampourasD η (-u) = bampourasD η u := by
  rw [bampourasD_def, bampourasD_def, neg_sq]; congr 1
  rw [← MeasureTheory.integral_mul_left_eq_self (μ := TauCeti.haarProb Circle) (fun ζ : Circle ↦
    ‖(1 + (u : ℂ) * (ζ : ℂ)) ^ 2 - (η : ℂ) * (u : ℂ) ^ 2 * (ζ : ℂ) ^ 2‖) (-1 : Circle)]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_); dsimp only
  rw [show (1 + ((-u : ℝ) : ℂ) * (ζ : ℂ)) ^ 2 - (η : ℂ) * ((-u : ℝ) : ℂ) ^ 2 * (ζ : ℂ) ^ 2 =
      (1 + (u : ℂ) * ((-1 * ζ : Circle) : ℂ)) ^ 2 -
        (η : ℂ) * (u : ℂ) ^ 2 * ((-1 * ζ : Circle) : ℂ) ^ 2 by
    rw [Circle.coe_mul, Circle.coe_neg, Circle.coe_one]; push_cast; ring]

private lemma continuous_bampourasF (m N : ℕ) : Continuous (bampourasF m N) := by
  rw [show bampourasF m N = fun z : Fin m × Fin N → Circle ↦ ∏ j : Fin m,
      (∑ r : Fin N, (z (j, r) : ℂ)) / (Real.sqrt (N : ℝ) : ℂ) from
    funext fun z ↦ by simp [bampourasF_def, bampourasL_def]]
  exact continuous_finsetProd _ fun j _ ↦ (continuous_finsetSum _ fun r _ ↦
    continuous_coe_circle.comp (continuous_apply (j, r))).div_const _

private def shiftBlockZero (m N : ℕ) (ζ : Circle) : Fin m × Fin N → Circle :=
  fun p ↦ if p.1.1 = 0 then ζ else 1

private theorem bampourasF_shiftBlockZero {m N : ℕ} (hm : 1 ≤ m) (ζ : Circle)
    (z : Fin m × Fin N → Circle) :
    bampourasF m N (shiftBlockZero m N ζ * z) = (ζ : ℂ) * bampourasF m N z := by
  let j0 : Fin m := ⟨0, hm⟩
  rw [bampourasF_def, bampourasF_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
  have h0 : bampourasL N (fun r ↦ (shiftBlockZero m N ζ * z) (j0, r)) =
      (ζ : ℂ) * bampourasL N (fun r ↦ z (j0, r)) := by
    rw [bampourasL_def, bampourasL_def, mul_div_assoc', Finset.mul_sum]
    exact congrArg (· / _) (Finset.sum_congr rfl fun r _ ↦ by simp [shiftBlockZero, j0])
  have hrest : ∏ j ∈ Finset.univ.erase j0,
        bampourasL N (fun r ↦ (shiftBlockZero m N ζ * z) (j, r)) =
      ∏ j ∈ Finset.univ.erase j0, bampourasL N (fun r ↦ z (j, r)) :=
    Finset.prod_congr rfl fun j hj ↦ by
      have hj0 : j.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
      congr 1; ext r; simp [shiftBlockZero, hj0]
  rw [h0, hrest, mul_assoc]

private theorem integral_circle_bampourasFt_shift (η : ℝ) (w : ℂ) :
    ∫ ζ : Circle, ‖(1 + (ζ : ℂ) * w) ^ 2 - (η : ℂ) * (ζ : ℂ) ^ 2 * w ^ 2‖
      ∂TauCeti.haarProb Circle = 1 + ‖w‖ ^ 2 - bampourasD η ‖w‖ := by
  by_cases hw : w = 0
  · subst hw; simp [bampourasD_zero]
  · let ω : Circle := ⟨w / (‖w‖ : ℂ), by
      change w / (‖w‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw)]⟩
    have hw_eq : w = (‖w‖ : ℂ) * (ω : ℂ) :=
      (mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))).symm
    have hrot := MeasureTheory.integral_mul_right_eq_self (μ := TauCeti.haarProb Circle)
      (fun ζ : Circle ↦
        ‖(1 + (‖w‖ : ℂ) * (ζ : ℂ)) ^ 2 - (η : ℂ) * (‖w‖ : ℂ) ^ 2 * (ζ : ℂ) ^ 2‖) ω
    rw [bampourasD_def, sub_sub_cancel, ← hrot]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_); dsimp only
    rw [show (1 + (ζ : ℂ) * w) ^ 2 - (η : ℂ) * (ζ : ℂ) ^ 2 * w ^ 2 =
        (1 + (‖w‖ : ℂ) * ((ζ * ω : Circle) : ℂ)) ^ 2 -
          (η : ℂ) * (‖w‖ : ℂ) ^ 2 * ((ζ * ω : Circle) : ℂ) ^ 2 by
      (conv_lhs => rw [hw_eq]); rw [Circle.coe_mul]; ring]

/-- Representation of the $L^1$ norm of $F_t$ in terms of $D_\eta$:
$\|F_t\|_{L^1(\mathbb{T}^{mN})} = 1 + t^2 - \int_{\mathbb{T}^{mN}} D_\eta(t |F(z)|)\,dm_{mN}(z)$.
-/
theorem integral_bampourasFt_norm_eq {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (t η : ℝ) :
    ∫ z : Fin m × Fin N → Circle, ‖bampourasFt m N t η z‖ ∂torusHaar (Fin m × Fin N) =
      1 + t ^ 2 - ∫ z : Fin m × Fin N → Circle,
        bampourasD η (t * ‖bampourasF m N z‖) ∂torusHaar (Fin m × Fin N) := by
  have hF_cont := continuous_bampourasF m N
  let G : Circle × (Fin m × Fin N → Circle) → ℝ := fun p ↦
    ‖(1 + (t : ℂ) * (p.1 : ℂ) * bampourasF m N p.2) ^ 2 -
      (η : ℂ) * (t : ℂ) ^ 2 * (p.1 : ℂ) ^ 2 * bampourasF m N p.2 ^ 2‖
  have hG_int : Integrable G ((TauCeti.haarProb Circle).prod (torusHaar (Fin m × Fin N))) :=
    (by have := hF_cont; fun_prop : Continuous G).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hshift : ∀ ζ : Circle,
      ∫ z : Fin m × Fin N → Circle, ‖bampourasFt m N t η z‖ ∂torusHaar (Fin m × Fin N) =
        ∫ z : Fin m × Fin N → Circle, G (ζ, z) ∂torusHaar (Fin m × Fin N) := fun ζ ↦ by
    rw [← MeasureTheory.integral_mul_left_eq_self (μ := torusHaar (Fin m × Fin N))
      (fun z ↦ ‖bampourasFt m N t η z‖) (shiftBlockZero m N ζ)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [G]; rw [bampourasFt_def, bampourasF_shiftBlockZero hm ζ z]; congr 1; ring
  have hconst_int : ∫ z : Fin m × Fin N → Circle, ‖bampourasFt m N t η z‖
        ∂torusHaar (Fin m × Fin N) = ∫ ζ : Circle, ∫ z : Fin m × Fin N → Circle, G (ζ, z)
        ∂torusHaar (Fin m × Fin N) ∂TauCeti.haarProb Circle := by
    rw [← integral_congr_ae (Eventually.of_forall hshift)]; simp
  rw [hconst_int, MeasureTheory.integral_integral_swap hG_int]
  have hinner : ∀ z : Fin m × Fin N → Circle,
      (∫ ζ : Circle, G (ζ, z) ∂TauCeti.haarProb Circle) =
        1 + t ^ 2 * ‖bampourasF m N z‖ ^ 2 - bampourasD η (t * ‖bampourasF m N z‖) := fun z ↦ by
    have hG_eq : (fun ζ : Circle ↦ G (ζ, z)) = fun ζ : Circle ↦
        ‖(1 + (ζ : ℂ) * ((t : ℂ) * bampourasF m N z)) ^ 2 -
          (η : ℂ) * (ζ : ℂ) ^ 2 * ((t : ℂ) * bampourasF m N z) ^ 2‖ := by
      ext ζ; dsimp [G]; congr 1; ring
    rw [hG_eq, integral_circle_bampourasFt_shift η ((t : ℂ) * bampourasF m N z),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_pow]
    congr 1; rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, neg_mul, bampourasD_neg]
  simp_rw [hinner]
  have hsq_int : Integrable (fun z : Fin m × Fin N → Circle ↦ ‖bampourasF m N z‖ ^ 2)
      (torusHaar (Fin m × Fin N)) := integrable_torus (hF_cont.norm.pow 2)
  have hint1 : Integrable (fun z : Fin m × Fin N → Circle ↦ 1 + t ^ 2 * ‖bampourasF m N z‖ ^ 2)
      (torusHaar (Fin m × Fin N)) := (integrable_const _).add (hsq_int.const_mul _)
  have hint2 : Integrable (fun z : Fin m × Fin N → Circle ↦ bampourasD η (t * ‖bampourasF m N z‖))
      (torusHaar (Fin m × Fin N)) :=
    integrable_torus ((continuous_bampourasD η).comp (hF_cont.norm.const_mul t))
  rw [integral_sub hint1 hint2, integral_add (integrable_const _) (hsq_int.const_mul _),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one,
    integral_const_mul, integral_bampourasF_norm_sq hN, mul_one]

/-! ### 3. Upper Bounds on $|D_\eta(u)|$ -/

/-- Global quadratic upper bound $|D_\eta(u)| \le |\eta| u^2$ for all $\eta, u \in \mathbb{R}$. -/
theorem abs_bampourasD_le (η u : ℝ) : |bampourasD η u| ≤ |η| * u ^ 2 := by
  have hint1 : Integrable (fun ζ : Circle ↦ ‖(1 + (u : ℂ) * (ζ : ℂ)) ^ 2‖)
      (TauCeti.haarProb Circle) := integrable_circle (by fun_prop)
  have hint2 : Integrable (fun ζ : Circle ↦
        ‖(1 + (u : ℂ) * (ζ : ℂ)) ^ 2 - (η : ℂ) * (u : ℂ) ^ 2 * (ζ : ℂ) ^ 2‖)
      (TauCeti.haarProb Circle) := integrable_circle (by fun_prop)
  have heq : bampourasD η u = ∫ ζ : Circle, (‖(1 + (u : ℂ) * (ζ : ℂ)) ^ 2‖ -
      ‖(1 + (u : ℂ) * (ζ : ℂ)) ^ 2 - (η : ℂ) * (u : ℂ) ^ 2 * (ζ : ℂ) ^ 2‖)
      ∂TauCeti.haarProb Circle := by
    rw [bampourasD_def, ← integral_circle_one_add_mul_norm_sq u]
    simp_rw [← norm_pow (1 + (u : ℂ) * (_ : ℂ)) 2]; exact (integral_sub hint1 hint2).symm
  rw [heq, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const (|η| * u ^ 2))
    (Eventually.of_forall fun ζ ↦ ?_)).trans_eq (by simp))
  dsimp only; rw [Real.norm_eq_abs]; refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  rw [sub_sub_cancel, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Complex.norm_real, Circle.norm_coe, one_pow, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs]

private theorem one_div_sqrt_two_lt : (1 : ℝ) / Real.sqrt 2 < 177 / 250 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsq : (250 : ℝ) ^ 2 < (177 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt two_pos.le]; norm_num
  rw [div_lt_div_iff₀ hs (by norm_num)]; nlinarith [mul_pos (by norm_num : (0 : ℝ) < 177) hs]

private theorem twelve_mul_one_sub_inv_sqrt_two_sq_gt_one :
    1 ≤ 12 * (1 - 1 / Real.sqrt 2) ^ 2 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsq : (24 : ℝ) ^ 2 < (17 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt two_pos.le]; norm_num
  have hlt : 1 / Real.sqrt 2 < 17 / 24 := by
    rw [div_lt_div_iff₀ hs (by norm_num)]; nlinarith [mul_pos (by norm_num : (0 : ℝ) < 17) hs]
  nlinarith

private theorem bampourasD_eq_neg_integral_sq_of_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 6)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / Real.sqrt 2) :
    ∃ g : ℂ → ℂ,
      (∀ ζ : Circle, ‖g ((u : ℂ) * (ζ : ℂ)) - 1 - (u : ℂ) * (ζ : ℂ)‖ ^ 2 ≤
        12 * η ^ 2 * u ^ 4) ∧
      bampourasD η u = -∫ ζ : Circle,
        ‖g ((u : ℂ) * (ζ : ℂ)) - 1 - (u : ℂ) * (ζ : ℂ)‖ ^ 2 ∂TauCeti.haarProb Circle := by
  let R : ℝ := 177 / 250; have hR_ball : Metric.closedBall (0 : ℂ) u ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball (hu1.trans_lt one_div_sqrt_two_lt)
  let w : ℂ → ℂ := fun z ↦ (η : ℂ) * z ^ 2 / (1 + z) ^ 2
  let s : ℂ → ℂ := fun z ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - w z))
  let g : ℂ → ℂ := fun z ↦ (1 + z) * s z; let q : ℂ → ℂ := fun z ↦ -(η : ℂ) / (g z + 1 + z)
  have h1z_lb : ∀ z ∈ Metric.ball (0 : ℂ) R, 73 / 250 ≤ ‖1 + z‖ := fun z hz ↦ by
    have hzR : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have htri : (1 : ℝ) ≤ ‖1 + z‖ + ‖z‖ := by simpa using norm_sub_le (1 + z) z
    dsimp [R] at hzR; linarith
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) R, 1 + z ≠ 0 :=
    fun z hz ↦ norm_ne_zero_iff.mp (by linarith [h1z_lb z hz])
  have hw_lt : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖w z‖ ≤ 31329 / 31974 := fun z hz ↦ by
    have hzR : ‖z‖ ≤ R := by
      simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hz).le
    have hden : (73 / 250 : ℝ) ^ 2 ≤ ‖1 + z‖ ^ 2 := by have := h1z_lb z hz; nlinarith
    dsimp [w]; rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hη0]
    exact (div_le_div₀ (by positivity) (mul_le_mul hη1 (pow_le_pow_left₀ (norm_nonneg z) hzR 2)
      (by positivity) (by norm_num)) (by positivity) hden).trans (by norm_num [R])
  have hre_pos : ∀ z ∈ Metric.ball (0 : ℂ) R, 0 < (1 - w z).re := fun z hz ↦ by
    have := Complex.re_le_norm (w z); rw [Complex.sub_re, Complex.one_re]; linarith [hw_lt z hz]
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) R, 1 - w z ∈ Complex.slitPlane :=
    fun z hz ↦ Or.inl (hre_pos z hz)
  have hs_sq : ∀ z ∈ Metric.ball (0 : ℂ) R, (s z) ^ 2 = 1 - w z := fun z hz ↦ by
    dsimp [s]; rw [sq, ← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log (1 - w z) +
      (1 / 2 : ℂ) * Complex.log (1 - w z) = Complex.log (1 - w z) by ring,
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz))]
  have hg_sq : ∀ z ∈ Metric.ball (0 : ℂ) R, (g z) ^ 2 = (1 + z) ^ 2 - (η : ℂ) * z ^ 2 :=
    fun z hz ↦ by dsimp [g, w]; rw [mul_pow, hs_sq z hz, mul_sub, mul_one,
      mul_div_cancel₀ _ (pow_ne_zero 2 (h1z_ne z hz))]
  have hs_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) R, 0 < (s z).re := fun z hz ↦ by
    dsimp [s]
    have hhalf : ((1 / 2 : ℂ) * Complex.log (1 - w z)).im = (1 / 2 : ℝ) * (1 - w z).arg := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul, Complex.log_im]
    have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre_pos z hz)))
    rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
      (by rw [hhalf]; constructor <;> linarith [Real.pi_pos]))
  have hone_add_s : ∀ z ∈ Metric.ball (0 : ℂ) R, 1 ≤ ‖1 + s z‖ := fun z hz ↦
    (by rw [Complex.add_re, Complex.one_re]; linarith [hs_re_pos z hz] : 1 ≤ (1 + s z).re).trans
      (Complex.re_le_norm _)
  have hg_den_ne : ∀ z ∈ Metric.ball (0 : ℂ) R, g z + 1 + z ≠ 0 := fun z hz ↦ by
    rw [show g z + 1 + z = (1 + z) * (1 + s z) by dsimp [g]; ring]
    exact mul_ne_zero (h1z_ne z hz) (norm_ne_zero_iff.mp (by linarith [hone_add_s z hz]))
  have hsub_eq : ∀ z ∈ Metric.ball (0 : ℂ) R, g z - 1 - z = z ^ 2 * q z := fun z hz ↦ by
    have hfac : (g z - 1 - z) * (g z + 1 + z) = -(η : ℂ) * z ^ 2 := by
      linear_combination hg_sq z hz
    dsimp [q]; rw [div_eq_mul_inv, ← mul_assoc, eq_mul_inv_iff_mul_eq₀ (hg_den_ne z hz)]
    exact hfac.trans (by ring)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball (0 : ℂ) R) := fun z hz ↦ by
    have hw_diff : DifferentiableAt ℂ w z := ((differentiableAt_const _).mul
      (differentiableAt_id.pow 2)).div
      (((differentiableAt_const _).add differentiableAt_id).pow 2) (pow_ne_zero 2 (h1z_ne z hz))
    have hs_diff : DifferentiableAt ℂ s z := ((((differentiableAt_const (1 : ℂ)).sub
      hw_diff).clog (hslit z hz)).const_mul (1 / 2 : ℂ)).cexp
    have hg_diff : DifferentiableAt ℂ g z :=
      ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).mul hs_diff
    exact ((differentiableAt_const _).div ((hg_diff.add_const (1 : ℂ)).add differentiableAt_id)
      (hg_den_ne z hz)).differentiableWithinAt
  have hq_diffCl : DiffContOnCl ℂ q (Metric.ball (0 : ℂ) u) :=
    ⟨hq_diff.mono (Metric.ball_subset_ball (hu1.trans_lt one_div_sqrt_two_lt).le),
      (hq_diff.mono (Metric.closure_ball_subset_closedBall.trans hR_ball)).continuousOn⟩
  have hzq_diffCl : DiffContOnCl ℂ (fun z ↦ z * q z) (Metric.ball (0 : ℂ) u) :=
    ⟨differentiableOn_id.mul hq_diffCl.differentiableOn,
      continuousOn_id.mul hq_diffCl.continuousOn⟩
  have hball_u : ∀ ζ : Circle, (u : ℂ) * (ζ : ℂ) ∈ Metric.ball (0 : ℂ) R := fun ζ ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0,
      Circle.norm_coe, mul_one]; exact hu1.trans_lt one_div_sqrt_two_lt
  refine ⟨g, fun ζ ↦ ?_, ?_⟩
  · have hz := hball_u ζ
    rw [hsub_eq _ hz, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0,
      Circle.norm_coe, mul_one]
    have hden_pos : 0 < 1 - 1 / Real.sqrt 2 := by linarith [one_div_sqrt_two_lt]
    have hden_lb : 1 - 1 / Real.sqrt 2 ≤ ‖g ((u : ℂ) * (ζ : ℂ)) + 1 + (u : ℂ) * (ζ : ℂ)‖ := by
      have h1u : 1 - 1 / Real.sqrt 2 ≤ ‖1 + (u : ℂ) * (ζ : ℂ)‖ := by
        have htri : (1 : ℝ) ≤ ‖1 + (u : ℂ) * (ζ : ℂ)‖ + ‖(u : ℂ) * (ζ : ℂ)‖ := by
          simpa using norm_sub_le (1 + (u : ℂ) * (ζ : ℂ)) ((u : ℂ) * (ζ : ℂ))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0, Circle.norm_coe,
          mul_one] at htri; linarith
      rw [show g ((u : ℂ) * (ζ : ℂ)) + 1 + (u : ℂ) * (ζ : ℂ) =
          (1 + (u : ℂ) * (ζ : ℂ)) * (1 + s ((u : ℂ) * (ζ : ℂ))) by dsimp [g]; ring, norm_mul]
      simpa only [mul_one] using mul_le_mul h1u (hone_add_s _ hz) zero_le_one (norm_nonneg _)
    have hq_bound : ‖q ((u : ℂ) * (ζ : ℂ))‖ ≤ η / (1 - 1 / Real.sqrt 2) := by
      dsimp [q]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hη0]
      exact div_le_div_of_nonneg_left hη0 hden_pos hden_lb
    have h12 : (1 - 1 / Real.sqrt 2)⁻¹ ^ 2 ≤ 12 := by
      rw [inv_pow, inv_le_comm₀ (pow_pos hden_pos 2) (by norm_num)]
      nlinarith [twelve_mul_one_sub_inv_sqrt_two_sq_gt_one]
    have hle1 : (u ^ 2 * ‖q ((u : ℂ) * (ζ : ℂ))‖) ^ 2 ≤
        u ^ 4 * η ^ 2 * (1 - 1 / Real.sqrt 2)⁻¹ ^ 2 :=
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hq_bound (sq_nonneg u))
        2).trans_eq (by ring)
    exact hle1.trans ((mul_le_mul_of_nonneg_left h12 (by positivity)).trans_eq (by ring))
  · have hsub_cont : Continuous
        (fun ζ : Circle ↦ g ((u : ℂ) * (ζ : ℂ)) - 1 - (u : ℂ) * (ζ : ℂ)) :=
      (((continuousOn_id.pow 2).mul hq_diff.continuousOn).congr fun z hz ↦ hsub_eq z hz)
        |>.comp_continuous (continuous_coe_circle.const_mul (u : ℂ)) hball_u
    have hq_cont := hq_diff.continuousOn.comp_continuous
      (continuous_coe_circle.const_mul (u : ℂ)) hball_u
    have hcont : Continuous (fun ζ : Circle ↦ star (1 + (u : ℂ) * (ζ : ℂ)) *
        (g ((u : ℂ) * (ζ : ℂ)) - 1 - (u : ℂ) * (ζ : ℂ))) := by have := hsub_cont; fun_prop
    have h_orth : ∫ ζ : Circle, (star (1 + (u : ℂ) * (ζ : ℂ)) *
        (g ((u : ℂ) * (ζ : ℂ)) - 1 - (u : ℂ) * (ζ : ℂ))).re ∂TauCeti.haarProb Circle = 0 := by
      simp_rw [← RCLike.re_to_complex]; rw [integral_re (integrable_circle hcont),
        RCLike.re_to_complex]
      have hdecomp : (fun ζ : Circle ↦ star (1 + (u : ℂ) * (ζ : ℂ)) *
          (g ((u : ℂ) * (ζ : ℂ)) - 1 - (u : ℂ) * (ζ : ℂ))) = fun ζ : Circle ↦
            (u : ℂ) * ((ζ : ℂ) * (((u : ℂ) * (ζ : ℂ)) * q ((u : ℂ) * (ζ : ℂ)))) +
              (u : ℂ) ^ 3 * ((ζ : ℂ) * q ((u : ℂ) * (ζ : ℂ))) := by
        ext ζ
        have hζinv : ((ζ⁻¹ : Circle) : ℂ) = (ζ : ℂ)⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one])
        rw [hsub_eq _ (hball_u ζ), Complex.star_def, map_add, map_one, map_mul,
          Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, hζinv]; field_simp [ζ.coe_ne_zero]
      have hint_a : Integrable (fun ζ : Circle ↦ (u : ℂ) * ((ζ : ℂ) *
          (((u : ℂ) * (ζ : ℂ)) * q ((u : ℂ) * (ζ : ℂ))))) (TauCeti.haarProb Circle) :=
        integrable_circle ((continuous_coe_circle.mul
          ((continuous_coe_circle.const_mul (u : ℂ)).mul hq_cont)).const_mul (u : ℂ))
      have hint_b : Integrable (fun ζ : Circle ↦ (u : ℂ) ^ 3 *
          ((ζ : ℂ) * q ((u : ℂ) * (ζ : ℂ)))) (TauCeti.haarProb Circle) :=
        integrable_circle ((continuous_coe_circle.mul hq_cont).const_mul ((u : ℂ) ^ 3))
      rw [hdecomp, integral_add hint_a hint_b, integral_const_mul, integral_const_mul,
        integral_circle_mul_diffContOnCl_eq_zero hu0 hzq_diffCl,
        integral_circle_mul_diffContOnCl_eq_zero hu0 hq_diffCl,
        mul_zero, mul_zero, add_zero, Complex.zero_re]
    have hnorm_exp : ∀ ζ : Circle,
        ‖(1 + (u : ℂ) * (ζ : ℂ)) ^ 2 - (η : ℂ) * (u : ℂ) ^ 2 * (ζ : ℂ) ^ 2‖ =
          ‖1 + (u : ℂ) * (ζ : ℂ)‖ ^ 2 + 2 * (star (1 + (u : ℂ) * (ζ : ℂ)) *
            (g ((u : ℂ) * (ζ : ℂ)) - 1 - (u : ℂ) * (ζ : ℂ))).re +
            ‖g ((u : ℂ) * (ζ : ℂ)) - 1 - (u : ℂ) * (ζ : ℂ)‖ ^ 2 := fun ζ ↦ by
      rw [show (1 + (u : ℂ) * (ζ : ℂ)) ^ 2 - (η : ℂ) * (u : ℂ) ^ 2 * (ζ : ℂ) ^ 2 =
          g ((u : ℂ) * (ζ : ℂ)) ^ 2 by rw [hg_sq _ (hball_u ζ)]; ring,
        norm_pow, ← Complex.normSq_eq_norm_sq]
      set a := 1 + (u : ℂ) * (ζ : ℂ); set b := g ((u : ℂ) * (ζ : ℂ)) - 1 - (u : ℂ) * (ζ : ℂ)
      rw [show g ((u : ℂ) * (ζ : ℂ)) = a + b by dsimp [a, b]; ring,
        Complex.normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have hre_symm : (a * (starRingEnd ℂ) b).re = (star a * b).re := by
        rw [Complex.star_def, Complex.mul_re, Complex.mul_re]
        simp only [Complex.conj_re, Complex.conj_im]; ring
      rw [hre_symm]; ring
    have hint_A : Integrable (fun ζ : Circle ↦ ‖1 + (u : ℂ) * (ζ : ℂ)‖ ^ 2)
        (TauCeti.haarProb Circle) := integrable_circle (by fun_prop)
    have hint_B : Integrable (fun ζ : Circle ↦ 2 * (star (1 + (u : ℂ) * (ζ : ℂ)) *
        (g ((u : ℂ) * (ζ : ℂ)) - 1 - (u : ℂ) * (ζ : ℂ))).re) (TauCeti.haarProb Circle) :=
      integrable_circle (by have := hcont; fun_prop)
    have hint_AB : Integrable (fun ζ : Circle ↦ ‖1 + (u : ℂ) * (ζ : ℂ)‖ ^ 2 +
        2 * (star (1 + (u : ℂ) * (ζ : ℂ)) * (g ((u : ℂ) * (ζ : ℂ)) - 1 -
          (u : ℂ) * (ζ : ℂ))).re) (TauCeti.haarProb Circle) := hint_A.add hint_B
    have hint_C : Integrable (fun ζ : Circle ↦ ‖g ((u : ℂ) * (ζ : ℂ)) - 1 -
        (u : ℂ) * (ζ : ℂ)‖ ^ 2) (TauCeti.haarProb Circle) :=
      integrable_circle (hsub_cont.norm.pow 2)
    rw [bampourasD_def]; simp_rw [hnorm_exp]
    rw [integral_add hint_AB hint_C, integral_add hint_A hint_B,
      integral_circle_one_add_mul_norm_sq u, integral_const_mul, h_orth, mul_zero, add_zero]; ring

/-- Small-$u$ nonpositivity $D_\eta(u) \le 0$ for $0 \le \eta \le 1/6$ and
$0 \le u \le 1/\sqrt{2}$. -/
theorem bampourasD_nonpos_of_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 6) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 / Real.sqrt 2) : bampourasD η u ≤ 0 := by
  obtain ⟨g, _, hD⟩ := bampourasD_eq_neg_integral_sq_of_le hη0 hη1 hu0 hu1
  rw [hD, neg_nonpos]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Quartic small-$u$ bound $|D_\eta(u)| \le 12 \eta^2 u^4$ for $0 \le \eta \le 1/6$ and
$0 \le u \le 1/\sqrt{2}$. -/
theorem abs_bampourasD_le_of_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 6) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 / Real.sqrt 2) :
    |bampourasD η u| ≤ 12 * η ^ 2 * u ^ 4 := by
  obtain ⟨g, hbd, hD⟩ := bampourasD_eq_neg_integral_sq_of_le hη0 hη1 hu0 hu1
  rw [hD, abs_neg, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (integrable_const (12 * η ^ 2 * u ^ 4)) (Eventually.of_forall hbd)).trans_eq (by simp)

/-! ### 4. Integrability and Mellin Upper Bounds -/

private lemma integrableOn_Ioc_rpow_of_neg_one_lt {b s : ℝ} (hb : 0 ≤ b) (hs : -1 < s) :
    IntegrableOn (fun x : ℝ ↦ x ^ s) (Ioc 0 b) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' hs)

private lemma integral_Ioc_rpow_of_neg_one_lt {b s : ℝ} (hb : 0 ≤ b) (hs : -1 < s) :
    ∫ x in Ioc 0 b, x ^ s = b ^ (s + 1) / (s + 1) := by
  rw [← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl hs),
    Real.zero_rpow (by linarith), sub_zero]

/-- Integrability of $u \mapsto D_\eta(u) / u^{\kappa+1}$ on $(0, \infty)$ for $2 < \kappa < 4$
and $0 \le \eta \le 1/6$. -/
theorem integrableOn_bampourasD_div {η κ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 6)
    (hκ₂ : 2 < κ) (hκ₄ : κ < 4) :
    IntegrableOn (fun u : ℝ ↦ bampourasD η u / u ^ (κ + 1)) (Ioi 0) := by
  have hmeas : Measurable (fun u : ℝ ↦ bampourasD η u / u ^ (κ + 1)) :=
    (continuous_bampourasD η).measurable.div (measurable_id.pow_const _)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2), integrableOn_union]
  refine ⟨((integrableOn_Ioc_rpow_of_neg_one_lt (s := 3 - κ) (by positivity)
    (by linarith)).const_mul (12 * η ^ 2)).mono' hmeas.aestronglyMeasurable ?_,
    ((integrableOn_Ioi_rpow_of_lt (a := 1 - κ) (by linarith) (by positivity)).const_mul
      |η|).mono' hmeas.aestronglyMeasurable ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
    refine (div_le_div_of_nonneg_right (abs_bampourasD_le_of_le hη0 hη1 hu.1.le hu.2)
      (Real.rpow_nonneg hu.1.le _)).trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_natCast u 4, ← Real.rpow_sub hu.1]; ring_nf
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans (by positivity) hu
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    refine (div_le_div_of_nonneg_right (abs_bampourasD_le η u)
      (Real.rpow_nonneg hu_pos.le _)).trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_natCast u 2, ← Real.rpow_sub hu_pos]; ring_nf

/-- Mellin upper bound for the Schatten-$p$ comparison integral ($m \ge 1$, $p > 4$,
$2 < \kappa < 4$). -/
theorem integrableOn_mellinRhs_and_integral_le {m : ℕ} (hm : 1 ≤ m) {p κ : ℝ}
    (hp : 4 < p) (hκ₂ : 2 < κ) (hκ₄ : κ < 4) :
    IntegrableOn (fun t : ℝ ↦
      (1 + t ^ 2) * (1 - (1 + t ^ (2 * p) + ((2 : ℝ) ^ m - 2) * t ^ p) ^ (-(1 / p))) /
        t ^ (κ + 1)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ),
      (1 + t ^ 2) * (1 - (1 + t ^ (2 * p) + ((2 : ℝ) ^ m - 2) * t ^ p) ^ (-(1 / p))) /
        t ^ (κ + 1) ≤
      (4 / (p - κ) + 1 / κ + 1 / (κ - 2)) * (2 : ℝ) ^ ((m : ℝ) * κ / p) := by
  let a : ℝ := (2 : ℝ) ^ (-(m : ℝ) / p); have ha : 0 < a := Real.rpow_pos_of_pos two_pos _
  let f : ℝ → ℝ := fun t ↦ (1 + t ^ 2) *
    (1 - (1 + t ^ (2 * p) + ((2 : ℝ) ^ m - 2) * t ^ p) ^ (-(1 / p))) / t ^ (κ + 1)
  let y : ℝ → ℝ := fun x ↦
    (2 : ℝ) ^ (-2 * (m : ℝ)) * x ^ (2 * p) + ((2 : ℝ) ^ m - 2) * (2 : ℝ) ^ (-(m : ℝ)) * x ^ p
  let g : ℝ → ℝ := fun x ↦
    (1 + (2 : ℝ) ^ (-2 * (m : ℝ) / p) * x ^ 2) * (1 - (1 + y x) ^ (-(1 / p))) / x ^ (κ + 1)
  have hp0 : p ≠ 0 := by linarith
  have h2m_ge : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
  have hy_nn : ∀ x : ℝ, 0 < x → 0 ≤ y x := fun x hx ↦ add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr h2m_ge) (by positivity)) (Real.rpow_nonneg hx.le _))
  have hfg_eq : ∀ x ∈ Ioi (0 : ℝ), f (a * x) = a ^ (-(κ + 1)) * g x := fun x hx ↦ by
    have hap : a ^ p = (2 : ℝ) ^ (-(m : ℝ)) := by
      dsimp [a]; rw [← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hp0]
    have ha2p : a ^ (2 * p) = (2 : ℝ) ^ (-2 * (m : ℝ)) := by
      dsimp [a]; rw [← Real.rpow_mul two_pos.le]; congr 1; field_simp [hp0]
    have ha2 : a ^ 2 = (2 : ℝ) ^ (-2 * (m : ℝ) / p) := by
      dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    have hy_eq : 1 + (a * x) ^ (2 * p) + ((2 : ℝ) ^ m - 2) * (a * x) ^ p = 1 + y x := by
      rw [Real.mul_rpow ha.le hx.le, Real.mul_rpow ha.le hx.le, hap, ha2p]; dsimp [y]; ring
    dsimp [f, g]; rw [hy_eq, mul_pow, ha2, Real.mul_rpow ha.le hx.le, Real.rpow_neg ha.le]; ring
  have hg_meas : Measurable g := by dsimp [g, y]; fun_prop
  have hfac_bd : ∀ x : ℝ, 0 < x →
      0 ≤ 1 - (1 + y x) ^ (-(1 / p)) ∧ 1 - (1 + y x) ^ (-(1 / p)) ≤ 1 := fun x hx ↦
    ⟨sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hy_nn x hx])
      (by linarith [div_pos one_pos (by linarith : 0 < p)])),
      by linarith [Real.rpow_nonneg (by linarith [hy_nn x hx] : 0 ≤ 1 + y x) (-(1 / p))]⟩
  have hg_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x := fun x hx ↦
    div_nonneg (mul_nonneg (by positivity) (hfac_bd x hx).1) (Real.rpow_nonneg hx.le _)
  have h2a_le : (2 : ℝ) ^ (-2 * (m : ℝ) / p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num) (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hg_Ioc_bd : ∀ x ∈ Ioc (0 : ℝ) 1, g x ≤ 4 * x ^ (p - κ - 1) := fun x hx ↦ by
    have h1y : 1 ≤ 1 + y x := by linarith [hy_nn x hx.1]
    have hpow := Real.rpow_le_rpow_of_exponent_le h1y
      (by rw [neg_le_neg_iff, div_le_one (by linarith)]; linarith : (-1 : ℝ) ≤ -(1 / p))
    have hfac_y : 1 - (1 + y x) ^ (-(1 / p)) ≤ y x := by
      have hsub : 1 - (1 + y x) ^ (-(1 / p)) ≤ 1 - (1 + y x)⁻¹ := by
        simpa [Real.rpow_neg_one] using sub_le_sub_left hpow 1
      have hne : 1 + y x ≠ 0 := by linarith
      exact hsub.trans ((by field_simp [hne]; ring : 1 - (1 + y x)⁻¹ = y x / (1 + y x)) ▸
        div_le_self (hy_nn x hx.1) h1y)
    have hcoeff : ((2 : ℝ) ^ m - 2) * (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, sub_mul,
        mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)]
      linarith [show (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ m)⁻¹ by positivity]
    have hy_le : y x ≤ 2 * x ^ p := by
      have hx2p := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith : p ≤ 2 * p)
      have h2neg : (2 : ℝ) ^ (-2 * (m : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      dsimp [y]; linarith [mul_le_mul h2neg hx2p (Real.rpow_nonneg hx.1.le _) zero_le_one,
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hx.1.le p)]
    have h1x : 1 + (2 : ℝ) ^ (-2 * (m : ℝ) / p) * x ^ 2 ≤ 2 := by
      have : x ^ 2 ≤ 1 := pow_le_one₀ hx.1.le hx.2; nlinarith [sq_nonneg x]
    refine (div_le_div_of_nonneg_right (mul_le_mul h1x (hfac_y.trans hy_le) (hfac_bd x hx.1).1
      (by norm_num)) (Real.rpow_nonneg hx.1.le _)).trans_eq ?_
    rw [← mul_assoc, mul_div_assoc, ← Real.rpow_sub hx.1]; norm_num; ring_nf
  have hg_Ioi_bd : ∀ x ∈ Ioi (1 : ℝ), g x ≤ x ^ (-κ - 1) + x ^ (1 - κ) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_trans one_pos hx
    have h1x : 1 + (2 : ℝ) ^ (-2 * (m : ℝ) / p) * x ^ 2 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    refine (div_le_div_of_nonneg_right (mul_le_mul h1x (hfac_bd x hx_pos).2 (hfac_bd x hx_pos).1
      (by positivity)) (Real.rpow_nonneg hx_pos.le _)).trans_eq ?_
    rw [mul_one, add_div, one_div, ← Real.rpow_neg hx_pos.le, ← Real.rpow_natCast x 2,
      ← Real.rpow_sub hx_pos]; ring_nf
  have hmaj_Ioc : IntegrableOn (fun x : ℝ ↦ 4 * x ^ (p - κ - 1)) (Ioc 0 1) :=
    (integrableOn_Ioc_rpow_of_neg_one_lt zero_le_one (by linarith)).const_mul _
  have hmaj_Ioi : IntegrableOn (fun x : ℝ ↦ x ^ (-κ - 1) + x ^ (1 - κ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (a := -κ - 1) (by linarith) one_pos).add
      (integrableOn_Ioi_rpow_of_lt (a := 1 - κ) (by linarith) one_pos)
  have hg_Ioc : IntegrableOn g (Ioc 0 1) := hmaj_Ioc.mono' hg_meas.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_of_nonneg (hg_nn x hx.1)]; exact hg_Ioc_bd x hx)
  have hg_Ioi : IntegrableOn g (Ioi 1) := hmaj_Ioi.mono' hg_meas.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (hg_nn x (lt_trans one_pos hx))]; exact hg_Ioi_bd x hx)
  have hg_Ioi0 : IntegrableOn g (Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]; exact ⟨hg_Ioc, hg_Ioi⟩
  have hg_int_Ioc : ∫ x in Ioc 0 1, g x ≤ 4 / (p - κ) :=
    (setIntegral_mono_on hg_Ioc hmaj_Ioc measurableSet_Ioc hg_Ioc_bd).trans_eq (by
      rw [integral_const_mul, integral_Ioc_rpow_of_neg_one_lt zero_le_one (by linarith),
        Real.one_rpow]; ring_nf)
  have hg_int_Ioi : ∫ x in Ioi 1, g x ≤ 1 / κ + 1 / (κ - 2) :=
    (setIntegral_mono_on hg_Ioi hmaj_Ioi measurableSet_Ioi hg_Ioi_bd).trans_eq (by
      rw [integral_add (integrableOn_Ioi_rpow_of_lt (a := -κ - 1) (by linarith) one_pos)
          (integrableOn_Ioi_rpow_of_lt (a := 1 - κ) (by linarith) one_pos),
        integral_Ioi_rpow_of_lt (a := -κ - 1) (by linarith) one_pos,
        integral_Ioi_rpow_of_lt (a := 1 - κ) (by linarith) one_pos, Real.one_rpow, Real.one_rpow,
        show -κ - 1 + 1 = -κ by ring, show 1 - κ + 1 = -(κ - 2) by ring, neg_div, neg_div,
        div_neg, div_neg, neg_neg, neg_neg])
  have hg_int0 : ∫ x in Ioi 0, g x ≤ 4 / (p - κ) + 1 / κ + 1 / (κ - 2) := by
    have hsp := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hg_Ioc hg_Ioi
    rw [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] at hsp; linarith
  have hf_comp : IntegrableOn (fun x : ℝ ↦ f (a * x)) (Ioi 0) := IntegrableOn.congr_fun
    (hg_Ioi0.const_mul (a ^ (-(κ + 1)))) (fun x hx ↦ (hfg_eq x hx).symm) measurableSet_Ioi
  have hf_int : IntegrableOn f (Ioi 0) := by
    simpa only [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff f 0 ha).mp
      (by simpa only [mul_zero] using hf_comp)
  refine ⟨hf_int, ?_⟩
  have hsc := integral_comp_mul_left_Ioi f 0 ha
  rw [mul_zero, smul_eq_mul, setIntegral_congr_fun measurableSet_Ioi hfg_eq,
    integral_const_mul] at hsc
  have ha_pow : a * a ^ (-(κ + 1)) = (2 : ℝ) ^ ((m : ℝ) * κ / p) := by
    have h1 : a * a ^ (-(κ + 1)) = a ^ (1 : ℝ) * a ^ (-(κ + 1)) := by rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add ha, show (1 : ℝ) + -(κ + 1) = -κ by ring]
    dsimp [a]; rw [← Real.rpow_mul two_pos.le]; congr 1; ring
  have hf_eq : ∫ t in Ioi 0, f t = (2 : ℝ) ^ ((m : ℝ) * κ / p) * ∫ x in Ioi 0, g x := by
    rw [show ∫ t in Ioi 0, f t = a * (a⁻¹ * ∫ t in Ioi 0, f t) by
      rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul], ← hsc, ← mul_assoc, ha_pow]
  rw [hf_eq, mul_comm ((2 : ℝ) ^ _)]
  exact mul_le_mul_of_nonneg_right hg_int0 (Real.rpow_nonneg two_pos.le _)

/-- Fubini and scaling factorization of the double Mellin integral of $D_\eta(t |F(z)|)$. -/
theorem integral_Ioi_bampourasD_eq {m N : ℕ} {η κ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 6)
    (hκ₂ : 2 < κ) (hκ₄ : κ < 4) :
    IntegrableOn (fun t : ℝ ↦
      (∫ z : Fin m × Fin N → Circle, bampourasD η (t * ‖bampourasF m N z‖)
        ∂torusHaar (Fin m × Fin N)) / t ^ (κ + 1)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ),
      (∫ z : Fin m × Fin N → Circle, bampourasD η (t * ‖bampourasF m N z‖)
        ∂torusHaar (Fin m × Fin N)) / t ^ (κ + 1) =
      bampourasI κ η * (∫ w : Fin N → Circle, ‖bampourasL N w‖ ^ κ ∂torusHaar (Fin N)) ^ m := by
  let H : ℝ × (Fin m × Fin N → Circle) → ℝ := fun p ↦
    bampourasD η (p.1 * ‖bampourasF m N p.2‖) / p.1 ^ (κ + 1)
  have hH_meas : Measurable H := ((continuous_bampourasD η).comp (continuous_fst.mul
    ((continuous_bampourasF m N).comp continuous_snd).norm)).measurable.div
    (measurable_fst.pow_const _)
  have hD_int := integrableOn_bampourasD_div hη0 hη1 hκ₂ hκ₄; have hκ0 : κ ≠ 0 := by linarith
  have hinner : ∀ z : Fin m × Fin N → Circle,
      Integrable (fun t : ℝ ↦ H (t, z)) (volume.restrict (Ioi 0)) ∧
      ∫ t in Ioi (0 : ℝ), ‖H (t, z)‖ =
        (∫ u in Ioi (0 : ℝ), ‖bampourasD η u / u ^ (κ + 1)‖) * ‖bampourasF m N z‖ ^ κ ∧
      ∫ t in Ioi (0 : ℝ), H (t, z) = bampourasI κ η * ‖bampourasF m N z‖ ^ κ := fun z ↦ by
    let a : ℝ := ‖bampourasF m N z‖
    rcases (norm_nonneg (bampourasF m N z)).eq_or_lt with ha0 | ha_pos
    · have hHz : ∀ t : ℝ, H (t, z) = 0 := fun t ↦ by
        dsimp [H]; rw [← ha0, mul_zero, bampourasD_zero, zero_div]
      exact ⟨(funext hHz : (fun t : ℝ ↦ H (t, z)) = 0) ▸ integrable_zero _ _ _,
        by simp_rw [hHz, norm_zero, integral_zero, ← ha0, Real.zero_rpow hκ0, mul_zero],
        by simp_rw [hHz, integral_zero, ← ha0, Real.zero_rpow hκ0, mul_zero]⟩
    · have hpw : EqOn (fun t : ℝ ↦ H (t, z))
          (fun t : ℝ ↦ a ^ (κ + 1) * (bampourasD η (a * t) / (a * t) ^ (κ + 1))) (Ioi 0) :=
        fun t ht ↦ by
          have ht0 : (0 : ℝ) < t := ht; dsimp [H, a]
          rw [mul_comm t ‖bampourasF m N z‖, Real.mul_rpow ha_pos.le ht0.le]
          field_simp [(Real.rpow_pos_of_pos ha_pos (κ + 1)).ne']
      have hcomp_int : IntegrableOn (fun t : ℝ ↦ bampourasD η (a * t) / (a * t) ^ (κ + 1))
          (Ioi 0) := (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ bampourasD η u / u ^ (κ + 1)) 0 ha_pos).mpr (by simpa using hD_int)
      have ha_exp : a ^ (κ + 1) * ‖bampourasF m N z‖⁻¹ = a ^ κ := by
        change a ^ (κ + 1) * a⁻¹ = a ^ κ
        rw [mul_comm, ← Real.rpow_neg_one, ← Real.rpow_add ha_pos]; congr 1; ring
      have hsc_n :=
        integral_comp_mul_left_Ioi (fun u : ℝ ↦ ‖bampourasD η u / u ^ (κ + 1)‖) 0 ha_pos
      have hsc_d := integral_comp_mul_left_Ioi (fun u : ℝ ↦ bampourasD η u / u ^ (κ + 1)) 0 ha_pos
      rw [mul_zero, smul_eq_mul] at hsc_n hsc_d
      refine ⟨IntegrableOn.congr_fun (hcomp_int.const_mul (a ^ (κ + 1)))
          (fun t ht ↦ (hpw ht).symm) measurableSet_Ioi, ?_, ?_⟩
      · have hpw_norm : EqOn (fun t : ℝ ↦ ‖H (t, z)‖) (fun t : ℝ ↦
            a ^ (κ + 1) * ‖bampourasD η (a * t) / (a * t) ^ (κ + 1)‖) (Ioi 0) := fun t ht ↦ by
          have hpt := hpw ht; dsimp only at hpt ⊢
          rw [hpt, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ha_pos.le _)]
        rw [setIntegral_congr_fun measurableSet_Ioi hpw_norm, integral_const_mul, hsc_n,
          ← mul_assoc, ha_exp, mul_comm]
      · rw [← bampourasI_def] at hsc_d
        rw [setIntegral_congr_fun measurableSet_Ioi hpw, integral_const_mul, hsc_d,
          ← mul_assoc, ha_exp, mul_comm]
  have hrpow_int : Integrable (fun z : Fin m × Fin N → Circle ↦ ‖bampourasF m N z‖ ^ κ)
      (torusHaar (Fin m × Fin N)) :=
    integrable_torus ((continuous_bampourasF m N).norm.rpow_const fun _ ↦ Or.inr (by linarith))
  have hH_int : Integrable H ((volume.restrict (Ioi (0 : ℝ))).prod (torusHaar (Fin m × Fin N))) :=
    (integrable_prod_iff' hH_meas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun z ↦ (hinner z).1,
        by simp_rw [fun z ↦ (hinner z).2.1]; exact hrpow_int.const_mul _⟩
  have hdiv : (fun t : ℝ ↦ ∫ z : Fin m × Fin N → Circle, H (t, z) ∂torusHaar (Fin m × Fin N)) =
      fun t : ℝ ↦ (∫ z : Fin m × Fin N → Circle, bampourasD η (t * ‖bampourasF m N z‖)
        ∂torusHaar (Fin m × Fin N)) / t ^ (κ + 1) := by
    ext t; dsimp only [H]; exact integral_div _ _
  refine ⟨by rw [← hdiv]; exact hH_int.integral_prod_left, ?_⟩
  rw [← hdiv, integral_integral_swap hH_int]; simp_rw [fun z ↦ (hinner z).2.2]
  rw [integral_const_mul, integral_bampourasF_norm_rpow]

/-- Upper bound for the product of $I_\kappa(\eta)$ and the $m$-th power of the $\kappa$-th moment
of $L$ assuming the Schatten-$p$ dual $L^1$ lower bound on $F_t$. -/
theorem bampourasI_mul_moment_le {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {η p κ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 6) (hp : 4 < p) (hκ₂ : 2 < κ) (hκ₄ : κ < 4)
    (h_eq3 : ∀ t : ℝ, 0 < t →
      (1 + t ^ 2) / (1 + t ^ (2 * p) + ((2 : ℝ) ^ m - 2) * t ^ p) ^ (1 / p) ≤
        ∫ z : Fin m × Fin N → Circle, ‖bampourasFt m N t η z‖ ∂torusHaar (Fin m × Fin N)) :
    bampourasI κ η * (∫ w : Fin N → Circle, ‖bampourasL N w‖ ^ κ ∂torusHaar (Fin N)) ^ m ≤
      (4 / (p - κ) + 1 / κ + 1 / (κ - 2)) * (2 : ℝ) ^ ((m : ℝ) * κ / p) := by
  obtain ⟨hlhs_int, hlhs_eq⟩ := integral_Ioi_bampourasD_eq (m := m) (N := N) hη0 hη1 hκ₂ hκ₄
  obtain ⟨hrhs_int, hrhs_le⟩ := integrableOn_mellinRhs_and_integral_le hm hp hκ₂ hκ₄
  rw [← hlhs_eq]
  refine (setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioi fun t ht ↦ ?_).trans hrhs_le
  have h1 := (h_eq3 t ht).trans_eq (integral_bampourasFt_norm_eq hm hN t η)
  have h2m_ge : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
  have hden_pos : 0 ≤ 1 + t ^ (2 * p) + ((2 : ℝ) ^ m - 2) * t ^ p := by
    have := Real.rpow_nonneg ht.le (2 * p); have := Real.rpow_nonneg ht.le p; nlinarith
  have hsub : ∫ z : Fin m × Fin N → Circle, bampourasD η (t * ‖bampourasF m N z‖)
        ∂torusHaar (Fin m × Fin N) ≤
      (1 + t ^ 2) * (1 - (1 + t ^ (2 * p) + ((2 : ℝ) ^ m - 2) * t ^ p) ^ (-(1 / p))) := by
    rw [Real.rpow_neg hden_pos, mul_sub, mul_one, ← div_eq_mul_inv]; linarith
  exact div_le_div_of_nonneg_right hsub (Real.rpow_nonneg ht.le _)

/-! ### 5. Lower Bounds and Positivity of $I_\kappa(\eta)$ -/

private lemma sqrt_add_le_add_div {x y : ℝ} (hx : 0 < x) (hxy : 0 ≤ x ^ 2 + y) :
    Real.sqrt (x ^ 2 + y) ≤ x + y / (2 * x) := by
  refine Real.sqrt_le_iff.mpr ⟨by
    rw [add_div' _ _ _ (by positivity)]; exact div_nonneg (by nlinarith) (by positivity), ?_⟩
  nlinarith [sq_nonneg (y / (2 * x)),
    show (x + y / (2 * x)) ^ 2 - (x ^ 2 + y) = (y / (2 * x)) ^ 2 by field_simp [hx.ne']; ring]

/-- Pointwise Cauchy--Schwarz lower bound for $D_\eta(u)$ when $\eta \ge 0$. -/
theorem bampourasD_ge {η u : ℝ} (hη0 : 0 ≤ η) :
    -(2 * η * u ^ 2 * (1 - u ^ 2) + η ^ 2 * u ^ 4) / (2 * (1 + u ^ 2)) ≤ bampourasD η u := by
  let a : ℝ := (1 + Real.sqrt η) * u; let b : ℝ := (1 - Real.sqrt η) * u
  have hprod : ∀ ζ : Circle,
      ‖(1 + (u : ℂ) * (ζ : ℂ)) ^ 2 - (η : ℂ) * (u : ℂ) ^ 2 * (ζ : ℂ) ^ 2‖ =
        ‖1 + (a : ℂ) * (ζ : ℂ)‖ * ‖1 + (b : ℂ) * (ζ : ℂ)‖ := fun ζ ↦ by
    have hs : ((Real.sqrt η : ℝ) : ℂ) ^ 2 = (η : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hη0]
    rw [show (1 + (u : ℂ) * (ζ : ℂ)) ^ 2 - (η : ℂ) * (u : ℂ) ^ 2 * (ζ : ℂ) ^ 2 =
        (1 + (a : ℂ) * (ζ : ℂ)) * (1 + (b : ℂ) * (ζ : ℂ)) by
      dsimp [a, b]; push_cast; linear_combination (u : ℂ) ^ 2 * (ζ : ℂ) ^ 2 * hs, norm_mul]
  have hf_cont : Continuous (fun ζ : Circle ↦ ‖1 + (a : ℂ) * (ζ : ℂ)‖) := by fun_prop
  have hg_cont : Continuous (fun ζ : Circle ↦ ‖1 + (b : ℂ) * (ζ : ℂ)‖) := by fun_prop
  have hCS : ∫ ζ : Circle, ‖1 + (a : ℂ) * (ζ : ℂ)‖ * ‖1 + (b : ℂ) * (ζ : ℂ)‖
        ∂TauCeti.haarProb Circle ≤
      Real.sqrt ((∫ ζ : Circle, ‖1 + (a : ℂ) * (ζ : ℂ)‖ ^ 2 ∂TauCeti.haarProb Circle) *
        (∫ ζ : Circle, ‖1 + (b : ℂ) * (ζ : ℂ)‖ ^ 2 ∂TauCeti.haarProb Circle)) := by
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hf_cont.memLp_of_hasCompactSupport (μ := TauCeti.haarProb Circle)
        (HasCompactSupport.of_compactSpace _))
      (hg_cont.memLp_of_hasCompactSupport (μ := TauCeti.haarProb Circle)
        (HasCompactSupport.of_compactSpace _))
    norm_num only [Real.rpow_two] at hcs
    simpa only [← one_div, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] using hcs
  rw [integral_circle_one_add_mul_norm_sq a, integral_circle_one_add_mul_norm_sq b] at hCS
  have hs2 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη0
  have hmul_id : (1 + a ^ 2) * (1 + b ^ 2) =
      (1 + u ^ 2) ^ 2 + (2 * η * u ^ 2 * (1 - u ^ 2) + η ^ 2 * u ^ 4) := by
    have h1 : (1 + Real.sqrt η) ^ 2 + (1 - Real.sqrt η) ^ 2 = 2 + 2 * η := by
      linear_combination 2 * hs2
    have h2 : (1 + Real.sqrt η) * (1 - Real.sqrt η) = 1 - η := by linear_combination -hs2
    dsimp [a, b]; calc (1 + ((1 + Real.sqrt η) * u) ^ 2) * (1 + ((1 - Real.sqrt η) * u) ^ 2)
        = 1 + ((1 + Real.sqrt η) ^ 2 + (1 - Real.sqrt η) ^ 2) * u ^ 2 +
          ((1 + Real.sqrt η) * (1 - Real.sqrt η)) ^ 2 * u ^ 4 := by ring
      _ = _ := by rw [h1, h2]; ring
  have hsqrt := sqrt_add_le_add_div (by positivity : 0 < 1 + u ^ 2)
    (by rw [← hmul_id]; positivity)
  rw [← hmul_id] at hsqrt; rw [bampourasD_def, neg_div]; simp_rw [hprod]; linarith

/-- Small-$u$ lower bound on $\int_0^{1/\sqrt{2}} D_\eta(u) u^{-\kappa-1}\,du$ for
$2 < \kappa < 4$ and $0 \le \eta \le 1/6$. -/
theorem integral_Ioc_bampourasD_ge {η κ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 6)
    (hκ₂ : 2 < κ) (hκ₄ : κ < 4) :
    -(12 * η ^ 2 / (4 - κ)) ≤
      ∫ u in Ioc 0 (1 / Real.sqrt 2), bampourasD η u / u ^ (κ + 1) := by
  have hD_int := (integrableOn_bampourasD_div hη0 hη1 hκ₂ hκ₄).mono_set
    (Ioc_subset_Ioi_self : Ioc 0 (1 / Real.sqrt 2) ⊆ Ioi 0)
  have hmin_int : IntegrableOn (fun u : ℝ ↦ -(12 * η ^ 2) * u ^ (3 - κ))
      (Ioc 0 (1 / Real.sqrt 2)) :=
    (integrableOn_Ioc_rpow_of_neg_one_lt (by positivity) (by linarith)).const_mul _
  have hmono : ∫ u in Ioc 0 (1 / Real.sqrt 2), -(12 * η ^ 2) * u ^ (3 - κ) ≤
      ∫ u in Ioc 0 (1 / Real.sqrt 2), bampourasD η u / u ^ (κ + 1) := by
    refine setIntegral_mono_on hmin_int hD_int measurableSet_Ioc fun u hu ↦ ?_
    have hid : -(12 * η ^ 2) * u ^ (3 - κ) = -(12 * η ^ 2 * u ^ 4) / u ^ (κ + 1) := by
      rw [neg_mul, neg_div, mul_div_assoc, ← Real.rpow_natCast u 4, ← Real.rpow_sub hu.1]; ring_nf
    exact hid.symm ▸ div_le_div_of_nonneg_right
      (abs_le.mp (abs_bampourasD_le_of_le hη0 hη1 hu.1.le hu.2)).1 (Real.rpow_nonneg hu.1.le _)
  have hrpow_le : (1 / Real.sqrt 2) ^ (4 - κ) ≤ 1 := Real.rpow_le_one (by positivity)
    (div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (Real.sqrt_nonneg _)) (by linarith)
  have hint_eq : ∫ u in Ioc 0 (1 / Real.sqrt 2), -(12 * η ^ 2) * u ^ (3 - κ) =
      -(12 * η ^ 2) * ((1 / Real.sqrt 2) ^ (4 - κ) / (4 - κ)) := by
    rw [integral_const_mul, integral_Ioc_rpow_of_neg_one_lt (by positivity) (by linarith)]
    ring_nf
  have hle := mul_le_mul_of_nonpos_left
    (div_le_div_of_nonneg_right hrpow_le (show (0 : ℝ) ≤ 4 - κ by linarith))
    (by linarith [sq_nonneg η] : -(12 * η ^ 2) ≤ 0)
  linarith [show -(12 * η ^ 2 / (4 - κ)) = -(12 * η ^ 2) * (1 / (4 - κ)) by ring]

private lemma integrableOn_tail_rpow {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun u : ℝ ↦ (u ^ 2 - 1) / (u ^ s * (1 + u ^ 2))) (Ioi (1 / Real.sqrt 2)) := by
  have ha : 0 < 1 / Real.sqrt 2 := by positivity
  refine (integrableOn_Ioi_rpow_of_lt (a := -s) (by linarith) ha).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := lt_trans ha hu
  have hnum : |u ^ 2 - 1| ≤ 1 + u ^ 2 := (abs_add_le (u ^ 2) (-1)).trans_eq
    (by rw [abs_neg, abs_one, abs_of_nonneg (sq_nonneg u)]; ring)
  rw [Real.norm_eq_abs, abs_div,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos hu_pos _) (by positivity))]
  exact (div_le_div_of_nonneg_right hnum (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
    (by positivity))).trans_eq (by rw [div_mul_cancel_right₀ (by positivity :
      (0 : ℝ) < 1 + u ^ 2).ne', ← Real.rpow_neg hu_pos.le])

private theorem integral_Ioi_tail_comparison_eq :
    ∫ u in Ioi (1 / Real.sqrt 2), (u ^ 2 - 1) / (u ^ 3 * (1 + u ^ 2)) = Real.log 3 - 1 := by
  let a : ℝ := 1 / Real.sqrt 2; have ha : 0 < a := by positivity
  let G : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (u ^ 2)⁻¹ - Real.log (1 + (u ^ 2)⁻¹)
  have hcont : ContinuousWithinAt G (Ici a) a := by
    have hinv := ((continuous_pow 2).continuousAt (x := a)).inv₀ (pow_ne_zero 2 ha.ne')
    have hlog : ContinuousAt (fun u : ℝ ↦ Real.log (1 + (u ^ 2)⁻¹)) a :=
      (Real.continuousAt_log (show 1 + (a ^ 2)⁻¹ ≠ 0 by positivity)).comp
        (f := fun u : ℝ ↦ 1 + (u ^ 2)⁻¹) (continuousAt_const.add hinv)
    exact ((continuousAt_const.mul hinv).sub hlog).continuousWithinAt
  have hderiv : ∀ u ∈ Ioi a, HasDerivAt G ((u ^ 2 - 1) / (u ^ 3 * (1 + u ^ 2))) u := fun u hu ↦ by
    have hu_pos : 0 < u := lt_trans ha hu; have hd_inv := (by simpa using hasDerivAt_pow 2 u :
      HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u).inv (pow_ne_zero 2 hu_pos.ne')
    have hd_log := ((hasDerivAt_const u (1 : ℝ)).add hd_inv).log
      (show 1 + (u ^ 2)⁻¹ ≠ 0 by positivity)
    have hval : (1 / 2 : ℝ) * (-(2 * u) / (u ^ 2) ^ 2) -
        (0 + -(2 * u) / (u ^ 2) ^ 2) / (1 + (u ^ 2)⁻¹) =
        (u ^ 2 - 1) / (u ^ 3 * (1 + u ^ 2)) := by
      field_simp [hu_pos.ne', (by positivity : (0 : ℝ) < 1 + (u ^ 2)⁻¹).ne']; ring
    exact ((hd_inv.const_mul (1 / 2 : ℝ)).sub hd_log).congr_deriv hval
  have hint : IntegrableOn (fun u : ℝ ↦ (u ^ 2 - 1) / (u ^ 3 * (1 + u ^ 2))) (Ioi a) := by
    simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      integrableOn_tail_rpow (by norm_num : (1 : ℝ) < 3)
  have htend : Tendsto G atTop (𝓝 0) := by
    have hinv0 : Tendsto (fun u : ℝ ↦ (u ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using tendsto_const_nhds.add hinv0 : Tendsto (fun u : ℝ ↦ 1 + (u ^ 2)⁻¹) atTop _)
    rw [Real.log_one] at hlog; simpa [G] using (tendsto_const_nhds.mul hinv0).sub hlog
  have hGa : G a = 1 - Real.log 3 := by
    dsimp [G, a]; rw [div_pow, one_pow, Real.sq_sqrt two_pos.le]; norm_num
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend, hGa]; ring

/-- Global lower bound on $I_\kappa(\eta)$ for $2 < \kappa < 4$ and $0 \le \eta \le 1/6$:
$I_\kappa(\eta) \ge \eta(\log 3 - 1) - C_\kappa \eta^2$ for an explicit constant $C_\kappa > 0$.
-/
theorem bampourasI_ge {κ : ℝ} (hκ₂ : 2 < κ) (hκ₄ : κ < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 / 6 →
      η * (Real.log 3 - 1) - C * η ^ 2 ≤ bampourasI κ η := by
  let Cκ : ℝ := (1 / 2 : ℝ) * ∫ u in Ioi (1 / Real.sqrt 2), u ^ (3 - κ) / (1 + u ^ 2)
  let C : ℝ := 12 / (4 - κ) + Cκ; have ha : 0 < 1 / Real.sqrt 2 := by positivity
  have hCκ_int : IntegrableOn (fun u : ℝ ↦ u ^ (3 - κ) / (1 + u ^ 2))
      (Ioi (1 / Real.sqrt 2)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := 1 - κ) (by linarith) ha).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans ha hu
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hu_pos.le _) (by positivity))]
    refine (div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _) (sq_pos_of_pos hu_pos)
      (by linarith)).trans_eq ?_
    rw [← Real.rpow_natCast u 2, ← Real.rpow_sub hu_pos]; ring_nf
  have hCκ_nn : 0 ≤ Cκ := mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi
    fun u hu ↦ div_nonneg (Real.rpow_nonneg (le_trans ha.le hu.le) _) (by positivity))
  have hC_pos : 0 < C := by
    dsimp [C]; have : 0 < 12 / (4 - κ) := div_pos (by norm_num) (by linarith); linarith
  refine ⟨C, hC_pos, fun {η} hη0 hη1 ↦ ?_⟩
  have hD_int := integrableOn_bampourasD_div hη0 hη1 hκ₂ hκ₄
  have hIoc_int : IntegrableOn (fun u : ℝ ↦ bampourasD η u / u ^ (κ + 1))
      (Ioc 0 (1 / Real.sqrt 2)) := hD_int.mono_set Ioc_subset_Ioi_self
  have hIoi_int := hD_int.mono_set (Ioi_subset_Ioi ha.le)
  have hsplit : bampourasI κ η = (∫ u in Ioc 0 (1 / Real.sqrt 2), bampourasD η u / u ^ (κ + 1)) +
      ∫ u in Ioi (1 / Real.sqrt 2), bampourasD η u / u ^ (κ + 1) := by
    rw [bampourasI_def, ← Set.Ioc_union_Ioi_eq_Ioi ha.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc_int hIoi_int]
  have h1 := integral_Ioc_bampourasD_ge hη0 hη1 hκ₂ hκ₄
  have hterm1_int := integrableOn_tail_rpow (by linarith : 1 < κ - 1)
  have hterm2_int : IntegrableOn (fun u : ℝ ↦ (u ^ 2 - 1) / (u ^ 3 * (1 + u ^ 2)))
      (Ioi (1 / Real.sqrt 2)) := by
    simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      integrableOn_tail_rpow (by norm_num : (1 : ℝ) < 3)
  have hpw_ge : ∀ u ∈ Ioi (1 / Real.sqrt 2), η * ((u ^ 2 - 1) / (u ^ (κ - 1) * (1 + u ^ 2))) -
      (η ^ 2 / 2) * (u ^ (3 - κ) / (1 + u ^ 2)) ≤ bampourasD η u / u ^ (κ + 1) := fun u hu ↦ by
    have hu_pos : 0 < u := lt_trans ha hu; have hr2 : u ^ (3 - κ) = u ^ 4 / u ^ (κ + 1) := by
      rw [← Real.rpow_natCast u 4, ← Real.rpow_sub hu_pos]; ring_nf
    have hr1 : u ^ (κ + 1) = u ^ 2 * u ^ (κ - 1) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]; ring_nf
    have halg : -(2 * η * u ^ 2 * (1 - u ^ 2) + η ^ 2 * u ^ 4) / (2 * (1 + u ^ 2)) /
          u ^ (κ + 1) = η * ((u ^ 2 - 1) / (u ^ (κ - 1) * (1 + u ^ 2))) -
          (η ^ 2 / 2) * (u ^ (3 - κ) / (1 + u ^ 2)) := by
      rw [hr2, hr1]; field_simp [(Real.rpow_pos_of_pos hu_pos (κ - 1)).ne',
        (by positivity : (0 : ℝ) < 1 + u ^ 2).ne', hu_pos.ne']; ring
    exact halg ▸ div_le_div_of_nonneg_right (bampourasD_ge (u := u) hη0)
      (Real.rpow_nonneg hu_pos.le (κ + 1))
  have hcomp_pow : ∀ u ∈ Ioi (1 / Real.sqrt 2), (u ^ 2 - 1) / (u ^ 3 * (1 + u ^ 2)) ≤
      (u ^ 2 - 1) / (u ^ (κ - 1) * (1 + u ^ 2)) := fun u hu ↦ by
    have hu_pos : 0 < u := lt_trans ha hu
    rw [← div_div, ← div_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [show (u ^ 3 : ℝ) = u ^ (3 : ℝ) by norm_cast]; rcases le_total 1 u with hu1 | hu1
    · exact div_le_div_of_nonneg_left (by nlinarith) (Real.rpow_pos_of_pos hu_pos _)
        (Real.rpow_le_rpow_of_exponent_le hu1 (show κ - 1 ≤ 3 by linarith))
    · have hdiv := div_le_div_of_nonneg_left (by nlinarith : 0 ≤ 1 - u ^ 2)
        (Real.rpow_pos_of_pos hu_pos 3)
        (Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 (show κ - 1 ≤ 3 by linarith))
      linarith [show (1 - u ^ 2) / u ^ (κ - 1) = -((u ^ 2 - 1) / u ^ (κ - 1)) by ring,
        show (1 - u ^ 2) / u ^ (3 : ℝ) = -((u ^ 2 - 1) / u ^ (3 : ℝ)) by ring]
  have hm1 := setIntegral_mono_on ((hterm1_int.const_mul η).sub (hCκ_int.const_mul (η ^ 2 / 2)))
    hIoi_int measurableSet_Ioi hpw_ge
  dsimp only [Pi.sub_apply] at hm1
  rw [integral_sub (hterm1_int.const_mul η) (hCκ_int.const_mul (η ^ 2 / 2)),
    integral_const_mul, integral_const_mul] at hm1
  have hm2 := mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hterm2_int hterm1_int measurableSet_Ioi hcomp_pow) hη0
  rw [integral_Ioi_tail_comparison_eq] at hm2
  have hCκ_eq : (η ^ 2 / 2) * ∫ u in Ioi (1 / Real.sqrt 2), u ^ (3 - κ) / (1 + u ^ 2) =
      Cκ * η ^ 2 := by dsimp [Cκ]; ring
  have hC_eq : C * η ^ 2 = 12 * η ^ 2 / (4 - κ) + Cκ * η ^ 2 := by dsimp [C]; ring
  rw [hsplit]; linarith

/-- Existence of a small parameter $\eta \in (0, 1/6]$ for which $I_\kappa(\eta) > 0$,
for every $2 < \kappa < 4$. -/
theorem exists_eta_bampourasI_pos {κ : ℝ} (hκ₂ : 2 < κ) (hκ₄ : κ < 4) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 6 ∧ 0 < bampourasI κ η := by
  obtain ⟨C, hC_pos, hI_ge⟩ := bampourasI_ge hκ₂ hκ₄
  have hlog : 0 < Real.log 3 - 1 := sub_pos.mpr
    (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three)
  let η : ℝ := min (1 / 6) ((Real.log 3 - 1) / (2 * C))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hlog (by positivity))
  have hCη : C * η ≤ (Real.log 3 - 1) / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq (by field_simp [hC_pos.ne'])
  have hI_pos : 0 < η * (Real.log 3 - 1) - C * η ^ 2 := by
    rw [show η * (Real.log 3 - 1) - C * η ^ 2 = η * (Real.log 3 - 1 - C * η) by ring]
    exact mul_pos hη_pos (by linarith)
  exact ⟨η, hη_pos, min_le_left _ _, lt_of_lt_of_le hI_pos (hI_ge hη_pos.le (min_le_left _ _))⟩

end Papers.arxiv_2610_06728
