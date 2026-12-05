module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, William
   Artiles Roqueta, "Optimal Polynomial Stabilization of the Linearized Periodic
   Whitham--Boussinesq System", arXiv:2608.25226v1, https://arxiv.org/abs/2608.25226. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2608.25226/README.md.
-/

public import Papers.arxiv_2608_25226.Defs
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# High-Frequency Quasimode Estimates for the Periodic Whitham--Boussinesq System

This module constructs localized high-frequency quasimodes on `ℝ / (2πℤ)` supported away from the
damping region and establishes their energy normalization, conservative defect bound, damping
error bound, and combined damped quasimode estimate under standard Lean axioms.

## Main results

* `exists_smooth_bump_on_open`: existence of a smooth nonnegative bump function on `𝕋` supported
  inside any nonempty open set.
* `mulOp_eq_zero_of_disjoint_tsupport`: vanishing of `mulOp a 0` on frequency-shifted smooth
  profiles with disjoint pointwise product.
* `quasimodeH`, `quasimodeU`, `quasimodeDom`, `quasimode`, `quasimode_mem_domain`: high-frequency
  quasimode states `Z_N = (h_N, u_N) ∈ D(𝒜)`.
* `quasimode_norm_sq_eq`, `quasimode_normalization`: energy equipartition and uniform two-sided
  normalization of `‖Z_N‖`.
* `conservative_quasimode_error`: conservative defect estimate
  `‖(i ω_N - 𝒜) Z_N‖ ≤ C / √N`.
* `damping_quasimode_error`: damping estimate `‖𝒟 Z_N‖ ≤ C / N`.
* `damped_quasimode_error`: combined damped quasimode estimate
  `‖(i ω_N - 𝒜_d) Z_N‖ ≤ C / √N`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25226

open TauCeti
open scoped InnerProductSpace ContDiff TauCeti.CircleSobolev

/-! ### Smooth localized bump functions and disjoint multiplication -/

private theorem contDiff_ofReal_comp {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f x) :
    ContDiff ℝ ∞ fun x : ℝ ↦ (f x : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hf

private def smoothContMap {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) : C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun x ↦ (χ x : ℂ),
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 (contDiff_ofReal_comp hχ).continuous⟩

private theorem addCircle_mk_sub_int_mul (y : ℝ) (z : ℤ) :
    (QuotientAddGroup.mk (y - z * (2 * Real.pi)) : AddCircle (2 * Real.pi)) =
      QuotientAddGroup.mk y := by
  refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨z, ?_⟩)
  simp [zsmul_eq_mul]

/-- On any nonempty open subset `O ⊆ AddCircle (2π)`, there exists a smooth nonnegative function
`χ` positive at some point of `O` with topological support contained in `O`. -/
theorem exists_smooth_bump_on_open {O : Set (AddCircle (2 * Real.pi))}
    (hO_open : IsOpen O) (hO_ne : O.Nonempty) :
    ∃ χ : AddCircle (2 * Real.pi) → ℝ,
      (ContDiff ℝ ∞ fun x : ℝ ↦ χ x) ∧
      (∀ x, 0 ≤ χ x) ∧
      (∃ x ∈ O, 0 < χ x) ∧
      tsupport χ ⊆ O := by
  rcases hO_ne with ⟨x₀, hx₀⟩
  rcases QuotientAddGroup.mk_surjective x₀ with ⟨t₀, rfl⟩
  let q : ℝ → AddCircle (2 * Real.pi) := QuotientAddGroup.mk
  have hq_cont : Continuous q := continuous_quotient_mk'
  rcases Metric.isOpen_iff.mp (hO_open.preimage hq_cont) t₀ hx₀ with ⟨ε, hε, hball⟩
  let r : ℝ := min (ε / 2) (Real.pi / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos Real.pi_pos)
  have hr_le_pi : r ≤ Real.pi / 2 := min_le_right _ _
  have hcb_sub : Metric.closedBall t₀ r ⊆ q ⁻¹' O :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))).trans hball
  let f : ContDiffBump t₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let p : ℝ := 2 * Real.pi
  let a : ℝ := t₀ - Real.pi
  have hap : a + p = t₀ + Real.pi := by dsimp [a, p]; ring
  let χ : AddCircle (2 * Real.pi) → ℝ := fun x ↦ f (AddCircle.equivIoc p a x : ℝ)
  have hχ_Ioc : ∀ y : ℝ, y ∈ Set.Ioc a (a + p) → χ (q y) = f y := fun y hy ↦ by
    dsimp [χ, q]; rw [AddCircle.equivIoc_coe_of_mem hy]
  have hmk : ∀ (y : ℝ) (z : ℤ), q (y - z * p) = q y := addCircle_mk_sub_int_mul
  have hχ_smooth : ContDiff ℝ ∞ fun t : ℝ ↦ χ t := by
    rw [contDiff_iff_contDiffAt]
    intro t
    set u : ℝ := (AddCircle.equivIoc p a (q t) : ℝ)
    have hu_mem : u ∈ Set.Ioc a (a + p) := (AddCircle.equivIoc p a (q t)).2
    have hqu : q u = q t := (AddCircle.equivIoc p a).symm_apply_apply (q t)
    rcases AddSubgroup.mem_zmultiples_iff.mp (by
        simpa [sub_eq_add_neg, add_comm] using QuotientAddGroup.eq.mp hqu :
          t - u ∈ AddSubgroup.zmultiples p) with ⟨z, hz⟩
    have htz : t - z * p = u := by
      have hz' : z * p = t - u := by simpa [zsmul_eq_mul] using hz
      linarith
    by_cases hu_lt : u < a + p
    · have hmem : t ∈ Set.Ioo (a + z * p) (a + p + z * p) := ⟨by linarith [hu_mem.1], by linarith⟩
      have hf_shift : ContDiffAt ℝ ∞ (fun y : ℝ ↦ f (y - z * p)) t :=
        (f.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
      refine hf_shift.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
      change χ (q y) = f (y - z * p)
      rw [← hmk y z]
      exact hχ_Ioc (y - z * p) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · have hu_eq : u = t₀ + Real.pi := by linarith [hu_mem.2, hap]
      have hmem : t ∈ Set.Ioo (t - Real.pi / 4) (t + Real.pi / 4) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
      change χ (q y) = 0
      by_cases hle : y - z * p ≤ t₀ + Real.pi
      · rw [← hmk y z, hχ_Ioc _
          ⟨by linarith [hy.1, htz, hu_eq, hap, Real.pi_pos], by linarith [hap]⟩]
        apply f.zero_of_le_dist
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1, htz, hu_eq, Real.pi_pos])]
        change r ≤ (y - z * p) - t₀
        linarith [hy.1, htz, hu_eq, hr_le_pi, Real.pi_pos]
      · have hp_eq : ((z + 1 : ℤ) : ℝ) * p = z * p + 2 * Real.pi := by push_cast; dsimp [p]; ring
        rw [← hmk y (z + 1), hχ_Ioc _
          ⟨by linarith [hy.1, htz, hu_eq, hap, hp_eq, Real.pi_pos],
           by linarith [hy.2, htz, hu_eq, hap, hp_eq, Real.pi_pos]⟩]
        apply f.zero_of_le_dist
        rw [Real.dist_eq, abs_of_neg (by linarith [hy.2, htz, hu_eq, hp_eq, Real.pi_pos])]
        change r ≤ -((y - ((z + 1 : ℤ) : ℝ) * p) - t₀)
        linarith [hy.2, htz, hu_eq, hp_eq, hr_le_pi, Real.pi_pos]
  refine ⟨χ, hχ_smooth, fun _ ↦ f.nonneg, ⟨q t₀, hx₀, ?_⟩, ?_⟩
  · rw [hχ_Ioc t₀ ⟨by linarith [Real.pi_pos], by linarith [hap, Real.pi_pos]⟩,
      f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)]
    exact zero_lt_one
  · have hK_closed : IsClosed (q '' Metric.closedBall t₀ r) :=
      ((isCompact_closedBall t₀ r).image hq_cont).isClosed
    have hsupp_sub : Function.support χ ⊆ q '' Metric.closedBall t₀ r := by
      intro x hx
      refine ⟨(AddCircle.equivIoc p a x : ℝ), ?_, (AddCircle.equivIoc p a).symm_apply_apply x⟩
      by_contra hnot
      exact hx (f.zero_of_le_dist (lt_of_not_ge (by simpa [Metric.mem_closedBall] using hnot)).le)
    exact (closure_minimal hsupp_sub hK_closed).trans (Set.image_subset_iff.mpr hcb_sub)

private theorem shift_ofContinuousMap_eq_mulOp_single {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℤ) :
    CircleSobolev.shift N (CircleSobolev.ofContinuousMap (2 * Real.pi) (smoothContMap hχ)) =
      mulOp χ 0 (CircleSobolev.single N (1 : ℂ)) := by
  have hsum := CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff
    (f := fun x : AddCircle (2 * Real.pi) ↦ (χ x : ℂ)) (contDiff_ofReal_comp hχ) |(0 : ℝ)|
  ext k
  rw [CircleSobolev.coeff_shift, CircleSobolev.coeff_ofContinuousMap, mulOp_def,
    CircleSobolev.coeff_mulFourierSeries hsum]
  simp only [CircleSobolev.coeff_single, smul_eq_mul, smoothContMap]
  rw [tsum_eq_single (k - N)]
  · simp
  · intro m hm
    simp [Pi.single_eq_of_ne (show k - m ≠ N by omega)]

/-- If smooth real functions `a, χ` on `𝕋` satisfy `a x * χ x = 0` everywhere, then `mulOp a 0`
annihilates every frequency shift of `χ`. -/
theorem mulOp_eq_zero_of_disjoint_tsupport {a χ : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x)
    (hdisj : ∀ x, a x * χ x = 0) (N : ℤ) :
    mulOp a 0
      (CircleSobolev.shift N
        (CircleSobolev.ofContinuousMap (2 * Real.pi)
          ⟨fun x ↦ (χ x : ℂ),
            (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
              (Complex.ofRealCLM.contDiff.comp hχ).continuous⟩)) = 0 := by
  change mulOp a 0
    (CircleSobolev.shift N (CircleSobolev.ofContinuousMap (2 * Real.pi) (smoothContMap hχ))) = 0
  rw [shift_ofContinuousMap_eq_mulOp_single hχ N, ← ContinuousLinearMap.comp_apply,
    mulOp_comp ha hχ 0]
  have hzero : (fun x : AddCircle (2 * Real.pi) ↦ ((a x * χ x : ℝ) : ℂ)) = 0 := by
    funext x; simp [hdisj x]
  have hfc0 : ∀ m : ℤ, fourierCoeff (0 : AddCircle (2 * Real.pi) → ℂ) m = 0 :=
    fun m ↦ by simp [fourierCoeff]
  have hsum : Summable fun m : ℤ ↦ CircleSobolev.weight |(0 : ℝ)| m *
      ‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ ((a x * χ x : ℝ) : ℂ)) m‖ := by
    rw [hzero]; simp [hfc0]
  ext k
  rw [mulOp_def, CircleSobolev.coeff_mulFourierSeries hsum, hzero]
  simp [hfc0]

/-! ### High-frequency quasimode construction -/

private theorem summable_sq_weight_mul_norm_fourierCoeff {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (r : ℝ) :
    Summable fun j : ℤ ↦ (CircleSobolev.weight r j * ‖fourierCoeff (fun x ↦ (χ x : ℂ)) j‖) ^ 2 := by
  have h1 := CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff
    (f := fun x : AddCircle (2 * Real.pi) ↦ (χ x : ℂ)) (contDiff_ofReal_comp hχ) r
  have hnn : ∀ j : ℤ, 0 ≤ CircleSobolev.weight r j * ‖fourierCoeff (fun x ↦ (χ x : ℂ)) j‖ :=
    fun j ↦ mul_nonneg (CircleSobolev.weight_nonneg r j) (norm_nonneg _)
  refine h1.of_norm_bounded_eventually ?_
  filter_upwards [h1.tendsto_cofinite_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)]
    with j hj
  have hlt : CircleSobolev.weight r j * ‖fourierCoeff (fun x ↦ (χ x : ℂ)) j‖ < 1 := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (CircleSobolev.weight_nonneg r j)] using hj
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_left (hnn j) hlt.le

private def smoothProfileH {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) : CircleSobolev (1 / 2) ℂ :=
  CircleSobolev.ofℓ2
    ⟨fun j ↦ CircleSobolev.weight (1 / 2) j • fourierCoeff (fun x ↦ (χ x : ℂ)) j,
      (CircleSobolev.memℓp_weight_smul_iff _).mpr
        (summable_sq_weight_mul_norm_fourierCoeff hχ (1 / 2))⟩

private theorem coeff_smoothProfileH {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (j : ℤ) :
    (smoothProfileH hχ).coeff j = fourierCoeff (fun x ↦ (χ x : ℂ)) j := by
  rw [smoothProfileH, CircleSobolev.coeff_ofℓ2]
  dsimp only
  rw [smul_smul, ← CircleSobolev.weight_add, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
    CircleSobolev.weight_zero_left, one_smul]

/-- The surface-elevation component `h_N(x) = χ(x) e^{i N x}` of the `N`-th high-frequency
quasimode in `H^{1/2}(𝕋)`. -/
def quasimodeH {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) : CircleSobolev (1 / 2) ℂ :=
  CircleSobolev.shift (N : ℤ) (smoothProfileH hχ)

@[simp]
theorem coeff_quasimodeH {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) (k : ℤ) :
    (quasimodeH hχ N).coeff k = fourierCoeff (fun x ↦ (χ x : ℂ)) (k - (N : ℤ)) := by
  rw [quasimodeH, CircleSobolev.coeff_shift, coeff_smoothProfileH]

theorem inclusion_quasimodeH_eq_shift {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) :
    CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) (quasimodeH hχ N) =
      CircleSobolev.shift (N : ℤ)
        (CircleSobolev.ofContinuousMap (2 * Real.pi)
          ⟨fun x ↦ (χ x : ℂ),
            (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
              (Complex.ofRealCLM.contDiff.comp hχ).continuous⟩) := by
  ext k; simp

private theorem omega_pos_of_ne_zero {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0) :
    0 < omega β k := by
  rw [omega_def]; exact Real.sqrt_pos.mpr (mul_mSymbol_pos hβ hk)

private theorem pSymbol_mul_div_omega_sq {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0) :
    pSymbol β k * ((k : ℝ) / omega β k) ^ 2 = 1 := by
  have hsq : omega β k ^ 2 = (k : ℝ) ^ 2 * pSymbol β k := by
    rw [omega_sq_eq hβ k, ← mul_pSymbol_eq_mSymbol hβ k]; ring
  have hk2 : (k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hk)
  rw [div_pow, hsq]; field_simp [hk2, (pSymbol_pos hβ k).ne']

private theorem abs_div_omega_eq_inv_sqrt_pSymbol {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0) :
    |(k : ℝ) / omega β k| = (√(pSymbol β k))⁻¹ := by
  have hp := pSymbol_pos hβ k
  have hsq : |(k : ℝ) / omega β k| ^ 2 = ((√(pSymbol β k))⁻¹) ^ 2 := by
    rw [sq_abs, inv_pow, Real.sq_sqrt hp.le]
    have h1 := pSymbol_mul_div_omega_sq hβ hk
    field_simp [hp.ne'] at h1 ⊢; linarith
  nlinarith [abs_nonneg ((k : ℝ) / omega β k), inv_nonneg.mpr (Real.sqrt_nonneg (pSymbol β k))]

private theorem quasimodeU_memℓp {β : ℝ} (hβ : 0 < β) {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) :
    Memℓp (fun k : ℤ ↦ CircleSobolev.weight 0 k •
      (if k = 0 then (0 : ℂ) else -((k : ℂ) / (omega β k : ℂ)) * (quasimodeH hχ N).coeff k)) 2 := by
  rcases exists_pSymbol_bounds hβ with ⟨c, hc, _, _, hbound⟩
  refine CircleSobolev.memℓp_of_forall_le (a := quasimodeH hχ N) (C := (√c)⁻¹) fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, norm_zero, mul_zero]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (mul_nonneg (CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
  · simp only [hk, ↓reduceIte, CircleSobolev.weight_zero_left, one_mul, norm_mul, norm_neg,
      norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (omega_pos_of_ne_zero hβ hk)]
    rw [← abs_of_pos (omega_pos_of_ne_zero hβ hk), ← abs_div,
      abs_div_omega_eq_inv_sqrt_pSymbol hβ hk]
    have hsqrt_lo : √c * CircleSobolev.weight (-(1 / 2)) k ≤ √(pSymbol β k) := by
      have hw : √(CircleSobolev.weight (-1) k) = CircleSobolev.weight (-(1 / 2)) k := by
        have hsqw : CircleSobolev.weight (-(1 / 2)) k * CircleSobolev.weight (-(1 / 2)) k =
            CircleSobolev.weight (-1) k := by rw [← CircleSobolev.weight_add]; norm_num
        rw [← hsqw, Real.sqrt_mul_self (CircleSobolev.weight_nonneg _ _)]
      rw [← hw, ← Real.sqrt_mul hc.le]
      exact Real.sqrt_le_sqrt (hbound k).1
    have hinv : (√(pSymbol β k))⁻¹ ≤ (√c)⁻¹ * CircleSobolev.weight (1 / 2) k := by
      have hpos_l := mul_pos (Real.sqrt_pos.mpr hc) (CircleSobolev.weight_pos (-(1 / 2)) k)
      calc
        (√(pSymbol β k))⁻¹ ≤ (√c * CircleSobolev.weight (-(1 / 2)) k)⁻¹ :=
          (inv_le_inv₀ (Real.sqrt_pos.mpr (pSymbol_pos hβ k)) hpos_l).mpr hsqrt_lo
        _ = (√c)⁻¹ * CircleSobolev.weight (1 / 2) k := by
          rw [mul_inv, ← CircleSobolev.weight_neg, neg_neg]
    calc
      (√(pSymbol β k))⁻¹ * ‖(quasimodeH hχ N).coeff k‖
        ≤ ((√c)⁻¹ * CircleSobolev.weight (1 / 2) k) * ‖(quasimodeH hχ N).coeff k‖ :=
          mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ = (√c)⁻¹ * (CircleSobolev.weight (1 / 2) k * ‖(quasimodeH hχ N).coeff k‖) := by ring

/-- The velocity component `u_N ∈ L²(𝕋)` of the `N`-th high-frequency quasimode, with Fourier
coefficients `û_N(k) = -(k / ω_k) ĥ_N(k)` for `k ≠ 0` and `û_N(0) = 0`. -/
def quasimodeU {β : ℝ} (hβ : 0 < β) {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) : CircleSobolev 0 ℂ :=
  CircleSobolev.ofℓ2 ⟨_, quasimodeU_memℓp hβ hχ N⟩

@[simp]
theorem coeff_quasimodeU {β : ℝ} (hβ : 0 < β) {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) (k : ℤ) :
    (quasimodeU hβ hχ N).coeff k =
      if k = 0 then 0 else -((k : ℂ) / (omega β k : ℂ)) * (quasimodeH hχ N).coeff k := by
  rw [quasimodeU, CircleSobolev.coeff_ofℓ2]; simp

/-- The `N`-th quasimode viewed in the operator domain space `H^{1/2}(𝕋) × L²(𝕋)`. -/
def quasimodeDom {β : ℝ} (hβ : 0 < β) {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) : DomainSpace :=
  WithLp.toLp 2 (quasimodeH hχ N, quasimodeU hβ hχ N)

theorem quasimodeDom_def {β : ℝ} (hβ : 0 < β) {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) :
    quasimodeDom hβ hχ N = WithLp.toLp 2 (quasimodeH hχ N, quasimodeU hβ hχ N) := by rfl

/-- The `N`-th high-frequency quasimode `Z_N = (h_N, u_N)` in `EnergySpace β hβ`. -/
def quasimode {β : ℝ} (hβ : 0 < β) {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) : EnergySpace β hβ :=
  domainEmb hβ (quasimodeDom hβ hχ N)

theorem quasimode_def {β : ℝ} (hβ : 0 < β) {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) :
    quasimode hβ hχ N = domainEmb hβ (quasimodeDom hβ hχ N) := by rfl

@[simp]
theorem quasimode_h {β : ℝ} (hβ : 0 < β) {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) :
    (quasimode hβ hχ N).h =
      CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) (quasimodeH hχ N) := by
  simp [quasimode_def, quasimodeDom_def]

@[simp]
theorem quasimode_u {β : ℝ} (hβ : 0 < β) {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) :
    (quasimode hβ hχ N).u =
      CircleSobolev.inclusion (show (-1 / 2 : ℝ) ≤ 0 by norm_num) (quasimodeU hβ hχ N) := by
  simp [quasimode_def, quasimodeDom_def]

/-- Every high-frequency quasimode belongs to the domain of the conservative generator `𝒜`. -/
theorem quasimode_mem_domain {β : ℝ} (hβ : 0 < β) {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) :
    quasimode hβ hχ N ∈ (conservativeOp hβ).domain :=
  (mem_conservativeOp_domain_iff hβ _).mpr ⟨quasimodeDom hβ hχ N, rfl⟩

/-! ### Quasimode energy normalization -/

/-- Exact energy norm identity `‖Z_N‖² = 2 ‖h_N‖_{L²}² - |ĥ_N(0)|²`. -/
theorem quasimode_norm_sq_eq {β : ℝ} (hβ : 0 < β) {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) :
    ‖quasimode hβ hχ N‖ ^ 2 =
      2 * ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) (quasimodeH hχ N)‖ ^ 2 -
        ‖(quasimodeH hχ N).coeff 0‖ ^ 2 := by
  rw [EnergySpace.norm_sq_eq, quasimode_h, quasimode_u]
  set hN0 := CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) (quasimodeH hχ N)
  have hu_sq : ‖PβSqrt hβ (-1 / 2)
      (CircleSobolev.inclusion (show (-1 / 2 : ℝ) ≤ 0 by norm_num) (quasimodeU hβ hχ N))‖ ^ 2 =
      ‖hN0‖ ^ 2 - ‖(quasimodeH hχ N).coeff 0‖ ^ 2 := by
    rw [CircleSobolev.norm_sq_eq_tsum, CircleSobolev.norm_sq_eq_tsum]
    have hsum0 : Summable fun k : ℤ ↦ ‖(quasimodeH hχ N).coeff k‖ ^ 2 := by
      simpa [hN0] using (CircleSobolev.hasSum_norm_sq hN0).summable
    have hterm : ∀ k : ℤ, CircleSobolev.weight (2 * ((-1 / 2 : ℝ) + 1 / 2)) k *
        ‖(PβSqrt hβ (-1 / 2) (CircleSobolev.inclusion (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
          (quasimodeU hβ hχ N))).coeff k‖ ^ 2 =
        if k = 0 then 0 else ‖(quasimodeH hχ N).coeff k‖ ^ 2 := by
      intro k
      rw [show 2 * ((-1 / 2 : ℝ) + 1 / 2) = 0 by norm_num, CircleSobolev.weight_zero_left, one_mul,
        coeff_PβSqrt, CircleSobolev.coeff_inclusion, coeff_quasimodeU]
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [hk, ↓reduceIte, norm_mul, norm_neg, norm_div, Complex.norm_real,
          Complex.norm_intCast, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_pos (omega_pos_of_ne_zero hβ hk), mul_pow, div_pow,
          Real.sq_sqrt (pSymbol_pos hβ k).le, sq_abs]
        have heq := pSymbol_mul_div_omega_sq hβ hk
        rw [div_pow] at heq
        linear_combination ‖(quasimodeH hχ N).coeff k‖ ^ 2 * heq
    simp_rw [hterm, mul_zero, CircleSobolev.weight_zero_left, one_mul, hN0,
      CircleSobolev.coeff_inclusion]
    have hsum_ne : Summable fun k : ℤ ↦
        if k = 0 then (0 : ℝ) else ‖(quasimodeH hχ N).coeff k‖ ^ 2 :=
      hsum0.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
        (fun k ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
    have hsplit : (fun k : ℤ ↦ ‖(quasimodeH hχ N).coeff k‖ ^ 2) =
        fun k : ℤ ↦ (if k = 0 then (0 : ℝ) else ‖(quasimodeH hχ N).coeff k‖ ^ 2) +
          if k = 0 then ‖(quasimodeH hχ N).coeff 0‖ ^ 2 else 0 := by
      funext k; by_cases hk : k = 0 <;> simp [hk]
    have htsum : (∑' k : ℤ, ‖(quasimodeH hχ N).coeff k‖ ^ 2) =
        (∑' k : ℤ, if k = 0 then (0 : ℝ) else ‖(quasimodeH hχ N).coeff k‖ ^ 2) +
          ‖(quasimodeH hχ N).coeff 0‖ ^ 2 := by
      rw [hsplit, hsum_ne.tsum_add (hasSum_ite_eq (0 : ℤ) _).summable, tsum_ite_eq]
    linarith
  linarith

private theorem norm_inclusion_quasimodeH_eq {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (N : ℕ) :
    ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) (quasimodeH hχ N)‖ =
      ‖CircleSobolev.ofContinuousMap (2 * Real.pi) (smoothContMap hχ)‖ := by
  have hsq : ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) (quasimodeH hχ N)‖ ^ 2 =
      ‖CircleSobolev.ofContinuousMap (2 * Real.pi) (smoothContMap hχ)‖ ^ 2 := by
    rw [CircleSobolev.norm_sq_eq_tsum, CircleSobolev.norm_sq_eq_tsum]
    simp only [mul_zero, CircleSobolev.weight_zero_left, one_mul, CircleSobolev.coeff_inclusion,
      coeff_quasimodeH, CircleSobolev.coeff_ofContinuousMap, smoothContMap]
    exact (Equiv.subRight (N : ℤ)).tsum_eq
      (fun j : ℤ ↦ ‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (χ x : ℂ)) j‖ ^ 2)
  nlinarith [norm_nonneg (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (quasimodeH hχ N)),
    norm_nonneg (CircleSobolev.ofContinuousMap (2 * Real.pi) (smoothContMap hχ))]

private theorem norm_ofContinuousMap_pos_of_exists_ne_zero {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (hχne : ∃ x, χ x ≠ 0) :
    0 < ‖CircleSobolev.ofContinuousMap (2 * Real.pi) (smoothContMap hχ)‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hfc : ∀ n : ℤ, fourierCoeff (smoothContMap hχ) n = (0 : CircleSobolev 1 ℂ).coeff n := by
    intro n; simpa [CircleSobolev.coeff_ofContinuousMap] using
      congrArg (fun a : CircleSobolev 0 ℂ ↦ a.coeff n) h0
  have hzero := (CircleSobolev.toContinuousMap_eq_iff (T := 2 * Real.pi)
    (show (1 / 2 : ℝ) < 1 by norm_num) (0 : CircleSobolev 1 ℂ) (smoothContMap hχ)).mpr hfc
  rcases hχne with ⟨x, hx⟩
  have hval := congrArg (fun F : C(AddCircle (2 * Real.pi), ℂ) ↦ F x) hzero
  simp only [map_zero, ContinuousMap.zero_apply, smoothContMap, ContinuousMap.coe_mk] at hval
  exact hx (Complex.ofReal_eq_zero.mp hval.symm)

/-- For any nonzero smooth profile `χ`, the quasimode energy norms `‖Z_N‖` are uniformly bounded
above and below by positive constants for all sufficiently large `N`. -/
theorem quasimode_normalization {β : ℝ} (hβ : 0 < β) {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (hχne : ∃ x, χ x ≠ 0) :
    ∃ c > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c ≤ ‖quasimode hβ hχ N‖ ∧ ‖quasimode hβ hχ N‖ ≤ C := by
  set h0 := CircleSobolev.ofContinuousMap (2 * Real.pi) (smoothContMap hχ)
  have hh0_pos : 0 < ‖h0‖ := norm_ofContinuousMap_pos_of_exists_ne_zero hχ hχne
  have hχ1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) fun x : ℝ ↦ ((χ x : ℝ) : ℂ) :=
    (contDiff_ofReal_comp hχ).of_le (WithTop.coe_le_coe.mpr le_top)
  rcases TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le
      (f := fun x : AddCircle (2 * Real.pi) ↦ (χ x : ℂ)) (k := 1) hχ1 with ⟨M, hM⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max M 0 / ‖h0‖)
  refine ⟨‖h0‖, hh0_pos, √2 * ‖h0‖, mul_pos (Real.sqrt_pos.mpr two_pos) hh0_pos, max N₀ 1,
    fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
  have hN_gt : max M 0 / ‖h0‖ < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
  have hcoeff0 : ‖(quasimodeH hχ N).coeff 0‖ ≤ ‖h0‖ := by
    rw [coeff_quasimodeH, zero_sub]
    have hM' := hM (-(N : ℤ))
    simp only [pow_one, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hN_pos] at hM'
    have hmul : max M 0 < (N : ℝ) * ‖h0‖ := (div_lt_iff₀ hh0_pos).mp hN_gt
    nlinarith [le_max_left M 0]
  have hnorm_sq : ‖quasimode hβ hχ N‖ ^ 2 = 2 * ‖h0‖ ^ 2 - ‖(quasimodeH hχ N).coeff 0‖ ^ 2 := by
    rw [quasimode_norm_sq_eq hβ hχ N, norm_inclusion_quasimodeH_eq hχ N]
  have hcoeff_sq : ‖(quasimodeH hχ N).coeff 0‖ ^ 2 ≤ ‖h0‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg ((quasimodeH hχ N).coeff 0)]) hcoeff0
  refine ⟨?_, ?_⟩
  · nlinarith [norm_nonneg (quasimode hβ hχ N)]
  · have hhi : ‖quasimode hβ hχ N‖ ^ 2 ≤ (√2 * ‖h0‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt two_pos.le]; linarith [sq_nonneg ‖(quasimodeH hχ N).coeff 0‖]
    nlinarith [norm_nonneg (quasimode hβ hχ N), mul_pos (Real.sqrt_pos.mpr two_pos) hh0_pos]

/-! ### Conservative quasimode defect estimate -/

private theorem omega_sq_le {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    omega β k ^ 2 ≤ |(k : ℝ)| / β := by
  rw [omega_sq_eq hβ k, mSymbol_def]
  have hle : (k : ℝ) * Real.tanh (β * (k : ℝ)) ≤ |(k : ℝ)| := by
    calc (k : ℝ) * Real.tanh (β * (k : ℝ))
        ≤ |(k : ℝ)| * |Real.tanh (β * (k : ℝ))| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |(k : ℝ)| * 1 := mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one _).le (abs_nonneg _)
      _ = |(k : ℝ)| := mul_one _
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hle hβ.le

private theorem omega_nat_lower {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    √(Real.tanh β / β) * √(N : ℝ) ≤ omega β (N : ℤ) := by
  have htanh_pos : 0 < Real.tanh β := by simpa [Real.tanh_zero] using Real.tanh_strictMono hβ
  have hsq : (√(Real.tanh β / β) * √(N : ℝ)) ^ 2 ≤ omega β (N : ℤ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg htanh_pos.le hβ.le), Real.sq_sqrt (by positivity),
      omega_sq_eq hβ (N : ℤ), mSymbol_def, Int.cast_natCast, mul_comm (Real.tanh β / β)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (Real.tanh_strictMono.monotone (le_mul_of_one_le_right hβ.le (by exact_mod_cast hN))) hβ.le)
      (by positivity)
  nlinarith [omega_nonneg β (N : ℤ),
    mul_nonneg (Real.sqrt_nonneg (Real.tanh β / β)) (Real.sqrt_nonneg (N : ℝ))]

private theorem one_sub_tanh_le {x : ℝ} (hx : 0 < x) :
    1 - Real.tanh x ≤ 1 / x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hepos : 0 < Real.exp x := Real.exp_pos x
  have heneg : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hsub : 1 - (Real.exp x - Real.exp (-x)) / 2 / ((Real.exp x + Real.exp (-x)) / 2) =
      2 * Real.exp (-x) / (Real.exp x + Real.exp (-x)) := by
    have hden : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
    field_simp; ring
  have h2x : Real.exp x / Real.exp (-x) = Real.exp (2 * x) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [hsub]
  calc
    2 * Real.exp (-x) / (Real.exp x + Real.exp (-x))
      ≤ 2 * Real.exp (-x) / Real.exp x :=
        div_le_div_of_nonneg_left (by positivity) hepos (by linarith)
    _ = 2 / Real.exp (2 * x) := by rw [← h2x]; field_simp
    _ ≤ 2 / (2 * x) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity)
          (by linarith [Real.add_one_le_exp (2 * x)])
    _ = 1 / x := by field_simp

private theorem omega_diff_sq_le {β : ℝ} (hβ : 0 < β) :
    ∃ K > 0, ∀ N : ℕ, 2 ≤ N → ∀ k : ℤ,
      |omega β k - omega β (N : ℤ)| ^ 2 ≤ K * |(k - (N : ℤ) : ℝ)| ^ 2 / (N : ℝ) := by
  have htanh_pos : 0 < Real.tanh β := by simpa [Real.tanh_zero] using Real.tanh_strictMono hβ
  set cβ : ℝ := √(Real.tanh β / β)
  have hcβ : 0 < cβ := Real.sqrt_pos.mpr (div_pos htanh_pos hβ)
  set C₁ : ℝ := (1 + 2 / β) / (β * cβ)
  have hC₁ : 0 < C₁ := by positivity
  set K : ℝ := max (C₁ ^ 2) (20 / β)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun N hN k ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  by_cases hreg : |(k - (N : ℤ) : ℝ)| ≤ (N : ℝ) / 2
  · by_cases hkN : k = (N : ℤ)
    · subst hkN; simp
    · have hk_ge : (N : ℝ) / 2 ≤ (k : ℝ) := by
        have := (abs_le.mp hreg).1; push_cast at this; linarith
      have hj_ge1 : (1 : ℝ) ≤ |(k - (N : ℤ) : ℝ)| := by
        have h1 : (1 : ℝ) ≤ |((k - (N : ℤ) : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkN)
        simpa using h1
      have hmin_ge : β * ((N : ℝ) / 2) ≤ min (β * (k : ℝ)) (β * (N : ℝ)) :=
        le_min (mul_le_mul_of_nonneg_left hk_ge hβ.le)
          (mul_le_mul_of_nonneg_left (by linarith) hβ.le)
      have htanh_diff : |Real.tanh (β * (k : ℝ)) - Real.tanh (β * (N : ℝ))| ≤
          1 - Real.tanh (min (β * (k : ℝ)) (β * (N : ℝ))) :=
        abs_sub_le_iff.mpr
          ⟨by linarith [Real.tanh_strictMono.monotone (min_le_right (β * (k : ℝ)) (β * (N : ℝ))),
              Real.tanh_lt_one (β * (k : ℝ))],
           by linarith [Real.tanh_strictMono.monotone (min_le_left (β * (k : ℝ)) (β * (N : ℝ))),
              Real.tanh_lt_one (β * (N : ℝ))]⟩
      have hN_tanh : (N : ℝ) * |Real.tanh (β * (k : ℝ)) - Real.tanh (β * (N : ℝ))| ≤ 2 / β := by
        calc
          (N : ℝ) * |Real.tanh (β * (k : ℝ)) - Real.tanh (β * (N : ℝ))|
            ≤ (N : ℝ) * (1 / (β * ((N : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left
                (htanh_diff.trans ((one_sub_tanh_le (lt_of_lt_of_le (by positivity) hmin_ge)).trans
                  (one_div_le_one_div_of_le (by positivity) hmin_ge))) hNpos.le
          _ = 2 / β := by field_simp
      have hsq_diff : |omega β k ^ 2 - omega β (N : ℤ) ^ 2| ≤
          ((1 + 2 / β) / β) * |(k - (N : ℤ) : ℝ)| := by
        rw [omega_sq_eq hβ k, omega_sq_eq hβ (N : ℤ), mSymbol_def, mSymbol_def,
          show (k : ℝ) * (Real.tanh (β * (k : ℝ)) / β) -
              ((N : ℤ) : ℝ) * (Real.tanh (β * ((N : ℤ) : ℝ)) / β) =
            ((k - (N : ℤ) : ℝ) * Real.tanh (β * (k : ℝ)) +
              (N : ℝ) * (Real.tanh (β * (k : ℝ)) - Real.tanh (β * (N : ℝ)))) / β by
            push_cast; ring,
          abs_div, abs_of_pos hβ]
        have htri := abs_add_le ((k - (N : ℤ) : ℝ) * Real.tanh (β * (k : ℝ)))
          ((N : ℝ) * (Real.tanh (β * (k : ℝ)) - Real.tanh (β * (N : ℝ))))
        rw [abs_mul, abs_mul, abs_of_pos hNpos] at htri
        have ht1 : |(k - (N : ℤ) : ℝ)| * |Real.tanh (β * (k : ℝ))| ≤ |(k - (N : ℤ) : ℝ)| := by
          simpa using mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one _).le (abs_nonneg _)
        have ht2 : (N : ℝ) * |Real.tanh (β * (k : ℝ)) - Real.tanh (β * (N : ℝ))| ≤
            (2 / β) * |(k - (N : ℤ) : ℝ)| :=
          hN_tanh.trans (by
            simpa using mul_le_mul_of_nonneg_left hj_ge1 (show 0 ≤ 2 / β by positivity))
        calc _ ≤ (|(k - (N : ℤ) : ℝ)| + (2 / β) * |(k - (N : ℤ) : ℝ)|) / β :=
              div_le_div_of_nonneg_right (by linarith) hβ.le
          _ = ((1 + 2 / β) / β) * |(k - (N : ℤ) : ℝ)| := by ring
      have hlin : |omega β k - omega β (N : ℤ)| ≤ C₁ * |(k - (N : ℤ) : ℝ)| / √(N : ℝ) := by
        have hprod : |omega β k - omega β (N : ℤ)| * (omega β k + omega β (N : ℤ)) =
            |omega β k ^ 2 - omega β (N : ℤ) ^ 2| := by
          rw [← abs_of_nonneg (add_nonneg (omega_nonneg β k) (omega_nonneg β (N : ℤ))), ← abs_mul]
          congr 1; ring
        have hsum_lo : cβ * √(N : ℝ) ≤ omega β k + omega β (N : ℤ) := by
          linarith [omega_nat_lower hβ (by omega : 1 ≤ N), omega_nonneg β k]
        have h1 : |omega β k - omega β (N : ℤ)| * (cβ * √(N : ℝ)) ≤
            ((1 + 2 / β) / β) * |(k - (N : ℤ) : ℝ)| :=
          (mul_le_mul_of_nonneg_left hsum_lo (abs_nonneg _)).trans (hprod ▸ hsq_diff)
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hNpos)]
        calc
          |omega β k - omega β (N : ℤ)| * √(N : ℝ)
            = (|omega β k - omega β (N : ℤ)| * (cβ * √(N : ℝ))) / cβ := by field_simp [hcβ.ne']
          _ ≤ (((1 + 2 / β) / β) * |(k - (N : ℤ) : ℝ)|) / cβ :=
              div_le_div_of_nonneg_right h1 hcβ.le
          _ = C₁ * |(k - (N : ℤ) : ℝ)| := by dsimp [C₁]; field_simp [hβ.ne', hcβ.ne']
      calc
        |omega β k - omega β (N : ℤ)| ^ 2
          ≤ (C₁ * |(k - (N : ℤ) : ℝ)| / √(N : ℝ)) ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (omega β k - omega β (N : ℤ))]) hlin
        _ = C₁ ^ 2 * |(k - (N : ℤ) : ℝ)| ^ 2 / (N : ℝ) := by
            rw [div_pow, mul_pow, Real.sq_sqrt hNpos.le]
        _ ≤ K * |(k - (N : ℤ) : ℝ)| ^ 2 / (N : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hNpos.le
  · push Not at hreg
    have hN_le : (N : ℝ) ≤ 2 * |(k - (N : ℤ) : ℝ)| := by linarith
    have hk_le : |(k : ℝ)| ≤ 3 * |(k - (N : ℤ) : ℝ)| := by
      have htri := abs_add_le (k - (N : ℤ) : ℝ) (N : ℝ)
      rw [show (k - (N : ℤ) : ℝ) + (N : ℝ) = (k : ℝ) by push_cast; ring, abs_of_pos hNpos] at htri
      linarith
    have h2 := omega_sq_le hβ (N : ℤ)
    rw [Int.cast_natCast, abs_of_pos hNpos] at h2
    have hsq1 : |omega β k - omega β (N : ℤ)| ^ 2 ≤ (10 / β) * |(k - (N : ℤ) : ℝ)| := by
      have h1 := omega_sq_le hβ k
      have habs : |omega β k - omega β (N : ℤ)| ^ 2 ≤
          2 * (omega β k ^ 2 + omega β (N : ℤ) ^ 2) := by
        rw [sq_abs]; nlinarith [sq_nonneg (omega β k + omega β (N : ℤ))]
      have haux : 2 * (|(k : ℝ)| / β + (N : ℝ) / β) = (2 * (|(k : ℝ)| + (N : ℝ))) / β := by ring
      calc _ ≤ (2 * (|(k : ℝ)| + (N : ℝ))) / β := by linarith
        _ ≤ (2 * (3 * |(k - (N : ℤ) : ℝ)| + 2 * |(k - (N : ℤ) : ℝ)|)) / β :=
            div_le_div_of_nonneg_right (by linarith) hβ.le
        _ = (10 / β) * |(k - (N : ℤ) : ℝ)| := by ring
    have hnn10 : 0 ≤ (10 / β) * |(k - (N : ℤ) : ℝ)| := by positivity
    calc
      |omega β k - omega β (N : ℤ)| ^ 2
        ≤ ((10 / β) * |(k - (N : ℤ) : ℝ)|) * (2 * |(k - (N : ℤ) : ℝ)| / (N : ℝ)) :=
          hsq1.trans (by simpa using mul_le_mul_of_nonneg_left ((one_le_div hNpos).mpr hN_le) hnn10)
      _ = (20 / β) * |(k - (N : ℤ) : ℝ)| ^ 2 / (N : ℝ) := by ring
      _ ≤ K * |(k - (N : ℤ) : ℝ)| ^ 2 / (N : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hNpos.le

/-- Conservative quasimode defect estimate `‖(i ω_N - 𝒜) Z_N‖ ≤ C / √N` for sufficiently
large `N`. -/
theorem conservative_quasimode_error {β : ℝ} (hβ : 0 < β) {χ : AddCircle (2 * Real.pi) → ℝ}
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖(Complex.I * (omega β (N : ℤ) : ℂ)) • quasimode hβ hχ N -
          conservativeOp hβ ⟨quasimode hβ hχ N, quasimode_mem_domain hβ hχ N⟩‖ ≤
        C / √(N : ℝ) := by
  rcases omega_diff_sq_le hβ with ⟨K, hK, hωdiff⟩
  have hsumW := summable_sq_weight_mul_norm_fourierCoeff hχ 1
  set S : ℝ := ∑' j : ℤ, (CircleSobolev.weight 1 j * ‖fourierCoeff (fun x ↦ (χ x : ℂ)) j‖) ^ 2
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ sq_nonneg _
  refine ⟨√(2 * K * S) + 1, by positivity, 2, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set ZN := quasimode hβ hχ N
  set RN := (Complex.I * (omega β (N : ℤ) : ℂ)) • ZN -
      conservativeOp hβ ⟨ZN, quasimode_mem_domain hβ hχ N⟩
  have hA : conservativeOp hβ ⟨ZN, quasimode_mem_domain hβ hχ N⟩ =
      conservativeOpDom hβ (quasimodeDom hβ hχ N) :=
    conservativeOp_domainEmb hβ (quasimodeDom hβ hχ N)
  have hRN_h_coeff : ∀ k : ℤ, RN.h.coeff k =
      Complex.I * ((omega β (N : ℤ) : ℂ) - (omega β k : ℂ)) * (quasimodeH hχ N).coeff k := by
    intro k
    change ((Complex.I * (omega β (N : ℤ) : ℂ)) • ZN.h -
        (conservativeOp hβ ⟨ZN, quasimode_mem_domain hβ hχ N⟩).h).coeff k = _
    rw [hA, CircleSobolev.coeff_sub, Pi.sub_apply, CircleSobolev.coeff_smul, Pi.smul_apply,
      smul_eq_mul, quasimode_h, CircleSobolev.coeff_inclusion, conservativeOpDom_apply_h,
      quasimodeDom_def, WithLp.ofLp_toLp, coeff_Tβ, coeff_quasimodeU]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      have hωk : (omega β k : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (omega_pos_of_ne_zero hβ hk).ne'
      have hkm : (k : ℂ) * (mSymbol β k : ℂ) = (omega β k : ℂ) ^ 2 := by
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow, omega_sq_eq hβ k]
      have hterm : (-Complex.I) * (mSymbol β k : ℂ) *
          (-((k : ℂ) / (omega β k : ℂ)) * (quasimodeH hχ N).coeff k) =
          Complex.I * (omega β k : ℂ) * (quasimodeH hχ N).coeff k := by
        field_simp [hωk]
        linear_combination (quasimodeH hχ N).coeff k * hkm
      rw [hterm]; ring
  have hRN_u_norm : ∀ k : ℤ, ‖(PβSqrt hβ (-1 / 2) RN.u).coeff k‖ ^ 2 =
      if k = 0 then 0 else |omega β k - omega β (N : ℤ)| ^ 2 * ‖(quasimodeH hχ N).coeff k‖ ^ 2 := by
    intro k
    have hcoeff_u : RN.u.coeff k = if k = 0 then 0 else
        (-Complex.I) * ((k : ℂ) / (omega β k : ℂ)) *
          ((omega β (N : ℤ) : ℂ) - (omega β k : ℂ)) * (quasimodeH hχ N).coeff k := by
      change ((Complex.I * (omega β (N : ℤ) : ℂ)) • ZN.u -
          (conservativeOp hβ ⟨ZN, quasimode_mem_domain hβ hχ N⟩).u).coeff k = _
      rw [hA, CircleSobolev.coeff_sub, Pi.sub_apply, CircleSobolev.coeff_smul, Pi.smul_apply,
        smul_eq_mul, quasimode_u, CircleSobolev.coeff_inclusion, conservativeOpDom_apply_u,
        quasimodeDom_def, WithLp.ofLp_toLp, CircleSobolev.coeff_neg, Pi.neg_apply,
        CircleSobolev.coeff_derivative, coeff_quasimodeU]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
        show (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (2 * (Real.pi : ℂ))) =
          Complex.I * (k : ℂ) by field_simp]
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [hk, ↓reduceIte]
        have hωk : (omega β k : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (omega_pos_of_ne_zero hβ hk).ne'
        field_simp [hωk]; ring
    rw [coeff_PβSqrt, hcoeff_u]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      rw [← Complex.ofReal_sub, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I,
        one_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (omega_pos_of_ne_zero hβ hk), abs_sub_comm,
        mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (pSymbol_pos hβ k).le, sq_abs]
      have heq := pSymbol_mul_div_omega_sq hβ hk
      rw [div_pow] at heq
      linear_combination
        (|omega β k - omega β (N : ℤ)| ^ 2 * ‖(quasimodeH hχ N).coeff k‖ ^ 2) * heq
  have hsum_maj : Summable fun k : ℤ ↦ (K / (N : ℝ)) *
      (CircleSobolev.weight 1 (k - (N : ℤ)) *
        ‖fourierCoeff (fun x ↦ (χ x : ℂ)) (k - (N : ℤ))‖) ^ 2 :=
    (((Equiv.subRight (N : ℤ)).summable_iff).mpr hsumW).mul_left (K / (N : ℝ))
  have hpointwise : ∀ k : ℤ,
      |omega β k - omega β (N : ℤ)| ^ 2 * ‖(quasimodeH hχ N).coeff k‖ ^ 2 ≤
        (K / (N : ℝ)) * (CircleSobolev.weight 1 (k - (N : ℤ)) *
          ‖fourierCoeff (fun x ↦ (χ x : ℂ)) (k - (N : ℤ))‖) ^ 2 := by
    intro k
    rw [coeff_quasimodeH]
    have hj_le : |(k - (N : ℤ) : ℝ)| ≤ CircleSobolev.weight 1 (k - (N : ℤ)) := by
      rw [CircleSobolev.weight_def, Real.rpow_one]; push_cast; linarith
    have hj_sq : |(k - (N : ℤ) : ℝ)| ^ 2 ≤ CircleSobolev.weight 1 (k - (N : ℤ)) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (k - (N : ℤ) : ℝ),
        CircleSobolev.weight_nonneg 1 (k - (N : ℤ))]) hj_le
    calc
      |omega β k - omega β (N : ℤ)| ^ 2 * ‖fourierCoeff (fun x ↦ (χ x : ℂ)) (k - (N : ℤ))‖ ^ 2
        ≤ (K * CircleSobolev.weight 1 (k - (N : ℤ)) ^ 2 / (N : ℝ)) *
            ‖fourierCoeff (fun x ↦ (χ x : ℂ)) (k - (N : ℤ))‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ((hωdiff N hN k).trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hj_sq hK.le) hNpos.le)) (sq_nonneg _)
      _ = (K / (N : ℝ)) * (CircleSobolev.weight 1 (k - (N : ℤ)) *
            ‖fourierCoeff (fun x ↦ (χ x : ℂ)) (k - (N : ℤ))‖) ^ 2 := by ring
  have hsum_maj_eq : (∑' k : ℤ, (K / (N : ℝ)) * (CircleSobolev.weight 1 (k - (N : ℤ)) *
      ‖fourierCoeff (fun x ↦ (χ x : ℂ)) (k - (N : ℤ))‖) ^ 2) = (K / (N : ℝ)) * S := by
    rw [tsum_mul_left]; congr 1
    exact (Equiv.subRight (N : ℤ)).tsum_eq
      (fun j : ℤ ↦ (CircleSobolev.weight 1 j * ‖fourierCoeff (fun x ↦ (χ x : ℂ)) j‖) ^ 2)
  have hRN_h_le : ‖RN.h‖ ^ 2 ≤ (K / (N : ℝ)) * S := by
    rw [CircleSobolev.norm_sq_eq_tsum, ← hsum_maj_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (CircleSobolev.hasSum_norm_sq RN.h).summable hsum_maj
    rw [mul_zero, CircleSobolev.weight_zero_left, one_mul, hRN_h_coeff, ← Complex.ofReal_sub,
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, mul_pow]
    exact hpointwise k
  have hRN_u_le : ‖PβSqrt hβ (-1 / 2) RN.u‖ ^ 2 ≤ (K / (N : ℝ)) * S := by
    rw [CircleSobolev.norm_sq_eq_tsum, ← hsum_maj_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (CircleSobolev.hasSum_norm_sq (PβSqrt hβ (-1 / 2) RN.u)).summable hsum_maj
    rw [show 2 * ((-1 / 2 : ℝ) + 1 / 2) = 0 by norm_num, CircleSobolev.weight_zero_left, one_mul,
      hRN_u_norm]
    split_ifs
    · positivity
    · exact hpointwise k
  have hRN_sq : ‖RN‖ ^ 2 ≤ (√(2 * K * S) / √(N : ℝ)) ^ 2 := by
    rw [EnergySpace.norm_sq_eq, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hNpos.le]
    linarith [show (K / (N : ℝ)) * S + (K / (N : ℝ)) * S = (2 * K * S) / (N : ℝ) by ring]
  have hRN_le : ‖RN‖ ≤ √(2 * K * S) / √(N : ℝ) := by
    nlinarith [norm_nonneg RN, div_nonneg (Real.sqrt_nonneg (2 * K * S)) (Real.sqrt_nonneg (N : ℝ))]
  exact hRN_le.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

/-! ### Damping quasimode estimate and combined damped defect -/

private theorem dampingOp_quasimode_h_eq_zero {β : ℝ} (hβ : 0 < β)
    {a b χ : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x)
    (hdisj : ∀ x, a x * χ x = 0) (N : ℕ) :
    (dampingOp hβ a b (quasimode hβ hχ N)).h = 0 := by
  rw [dampingOp_apply_h hβ ha, quasimode_h, inclusion_quasimodeH_eq_shift hχ N]
  exact mulOp_eq_zero_of_disjoint_tsupport (ha.pow 2) hχ
    (fun x ↦ by rw [sq, mul_assoc, hdisj x, mul_zero]) (N : ℤ)

/-- Damping quasimode estimate `‖𝒟 Z_N‖ ≤ C / N` for sufficiently large `N` when `a · χ = 0`. -/
theorem damping_quasimode_error {β : ℝ} (hβ : 0 < β)
    {a b χ : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (hdisj : ∀ x, a x * χ x = 0) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖dampingOp hβ a b (quasimode hβ hχ N)‖ ≤ C / (N : ℝ) := by
  have hb2ℂ : ContDiff ℝ ∞ fun x : ℝ ↦ ((b x ^ 2 : ℝ) : ℂ) :=
    contDiff_ofReal_comp (f := fun x ↦ b x ^ 2) (hb.pow 2)
  have hsum_b0 := CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff
    (f := fun x : AddCircle (2 * Real.pi) ↦ ((b x ^ 2 : ℝ) : ℂ)) hb2ℂ |(0 : ℝ)|
  have hsum_bm := CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff
    (f := fun x : AddCircle (2 * Real.pi) ↦ ((b x ^ 2 : ℝ) : ℂ)) hb2ℂ |(-1 / 2 : ℝ)|
  have hsumW := summable_sq_weight_mul_norm_fourierCoeff hχ 1
  set S : ℝ := ∑' j : ℤ, (CircleSobolev.weight 1 j * ‖fourierCoeff (fun x ↦ (χ x : ℂ)) j‖) ^ 2
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ sq_nonneg _
  set M_P : ℝ := max 1 (2 / β)
  have hM_P : 0 ≤ M_P := le_trans zero_le_one (le_max_left _ _)
  let P := (PβSqrt hβ (-1 / 2)).toContinuousLinearMap
  let M := mulOp (fun x ↦ b x ^ 2) (-1 / 2)
  set C₀ : ℝ := ‖P‖ * ‖M‖ * √(M_P * S) + 1
  refine ⟨C₀, by positivity, 1, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set ZN := quasimode hβ hχ N
  set wN : CircleSobolev (-1 / 2) ℂ :=
    CircleSobolev.inclusion (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
      (CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 by norm_num) (Pβ hβ (-1 / 2) ZN.u))
  have hD_u : (dampingOp hβ a b ZN).u = M wN := by
    rw [dampingOp_apply_u hβ hb]; dsimp [M]; rw [mulOp_def, mulOp_def]
    exact CircleSobolev.inclusion_mulFourierSeries (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
      hsum_b0 hsum_bm _
  have hnorm_D : ‖dampingOp hβ a b ZN‖ = ‖P (M wN)‖ := by
    have hsq : ‖dampingOp hβ a b ZN‖ ^ 2 = ‖P (M wN)‖ ^ 2 := by
      rw [EnergySpace.norm_sq_eq, dampingOp_quasimode_h_eq_zero hβ ha hχ hdisj N, hD_u]
      simp [P]
    nlinarith [norm_nonneg (dampingOp hβ a b ZN), norm_nonneg (P (M wN))]
  have hsum_maj : Summable fun k : ℤ ↦ (M_P / (N : ℝ) ^ 2) *
      (CircleSobolev.weight 1 (k - (N : ℤ)) *
        ‖fourierCoeff (fun x ↦ (χ x : ℂ)) (k - (N : ℤ))‖) ^ 2 :=
    (((Equiv.subRight (N : ℤ)).summable_iff).mpr hsumW).mul_left (M_P / (N : ℝ) ^ 2)
  have hwN_sq : ‖wN‖ ^ 2 ≤ (M_P * S) / (N : ℝ) ^ 2 := by
    have hsum_eq : (∑' k : ℤ, (M_P / (N : ℝ) ^ 2) * (CircleSobolev.weight 1 (k - (N : ℤ)) *
        ‖fourierCoeff (fun x ↦ (χ x : ℂ)) (k - (N : ℤ))‖) ^ 2) = (M_P * S) / (N : ℝ) ^ 2 := by
      rw [tsum_mul_left, div_mul_eq_mul_div]; congr 2
      exact (Equiv.subRight (N : ℤ)).tsum_eq
        (fun j : ℤ ↦ (CircleSobolev.weight 1 j * ‖fourierCoeff (fun x ↦ (χ x : ℂ)) j‖) ^ 2)
    rw [CircleSobolev.norm_sq_eq_tsum, ← hsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (CircleSobolev.hasSum_norm_sq wN).summable hsum_maj
    rw [show 2 * (-1 / 2 : ℝ) = -1 by norm_num,
      show wN.coeff k = (pSymbol β k : ℂ) * (quasimodeU hβ hχ N).coeff k by simp [wN, ZN],
      coeff_quasimodeU]
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte, mul_zero, norm_zero, zero_pow two_ne_zero]; positivity
    · simp only [hk, ↓reduceIte, norm_mul, norm_neg, norm_div, Complex.norm_real,
        Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos (pSymbol_pos hβ k),
        abs_of_pos (omega_pos_of_ne_zero hβ hk), mul_pow, div_pow, sq_abs]
      have heq := pSymbol_mul_div_omega_sq hβ hk
      rw [div_pow] at heq
      have hpeq : pSymbol β k ^ 2 * ((k : ℝ) ^ 2 / omega β k ^ 2 *
          ‖(quasimodeH hχ N).coeff k‖ ^ 2) = pSymbol β k * ‖(quasimodeH hχ N).coeff k‖ ^ 2 := by
        linear_combination (pSymbol β k * ‖(quasimodeH hχ N).coeff k‖ ^ 2) * heq
      rw [hpeq, coeff_quasimodeH]
      have hw_add : CircleSobolev.weight (-1) k ≤
          CircleSobolev.weight 1 (k - (N : ℤ)) * CircleSobolev.weight (-1) (N : ℤ) := by
        simpa [sub_add_cancel] using CircleSobolev.weight_add_le (-1) (k - (N : ℤ)) (N : ℤ)
      have hwN_le : CircleSobolev.weight (-1) (N : ℤ) ≤ (N : ℝ)⁻¹ := by
        rw [CircleSobolev.weight_def, Real.rpow_neg_one, Int.cast_natCast, abs_of_pos hNpos]
        exact (inv_le_inv₀ (by linarith) hNpos).mpr (by linarith)
      have hw_sq : CircleSobolev.weight (-1) k ^ 2 ≤
          CircleSobolev.weight 1 (k - (N : ℤ)) ^ 2 / (N : ℝ) ^ 2 := by
        have h1 : CircleSobolev.weight (-1) k ≤
            CircleSobolev.weight 1 (k - (N : ℤ)) / (N : ℝ) := by
          rw [div_eq_mul_inv]
          exact hw_add.trans (mul_le_mul_of_nonneg_left hwN_le (CircleSobolev.weight_nonneg _ _))
        have h1_neg : -(CircleSobolev.weight 1 (k - (N : ℤ)) / (N : ℝ)) ≤
            CircleSobolev.weight (-1) k := by
          have hnn := div_nonneg (CircleSobolev.weight_nonneg 1 (k - (N : ℤ))) hNpos.le
          linarith [CircleSobolev.weight_nonneg (-1) k]
        simpa [div_pow] using sq_le_sq' h1_neg h1
      set csq := ‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (χ x : ℂ)) (k - (N : ℤ))‖ ^ 2
      have hcsq : 0 ≤ csq := sq_nonneg _
      calc
        CircleSobolev.weight (-1) k * (pSymbol β k * csq)
          ≤ CircleSobolev.weight (-1) k * ((M_P * CircleSobolev.weight (-1) k) * csq) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (pSymbol_le_mul_weight hβ k) hcsq)
              (CircleSobolev.weight_nonneg (-1) k)
        _ = M_P * CircleSobolev.weight (-1) k ^ 2 * csq := by ring
        _ ≤ M_P * (CircleSobolev.weight 1 (k - (N : ℤ)) ^ 2 / (N : ℝ) ^ 2) * csq :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_sq hM_P) hcsq
        _ = (M_P / (N : ℝ) ^ 2) * (CircleSobolev.weight 1 (k - (N : ℤ)) ^ 2 * csq) := by ring
  have hwN_le : ‖wN‖ ≤ √(M_P * S) / (N : ℝ) := by
    have hsq : ‖wN‖ ^ 2 ≤ (√(M_P * S) / (N : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; exact hwN_sq
    nlinarith [norm_nonneg wN, div_nonneg (Real.sqrt_nonneg (M_P * S)) hNpos.le]
  calc
    ‖dampingOp hβ a b ZN‖ = ‖P (M wN)‖ := hnorm_D
    _ ≤ ‖P‖ * (‖M‖ * ‖wN‖) :=
        (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _))
    _ ≤ (‖P‖ * ‖M‖ * √(M_P * S)) / (N : ℝ) := by
        rw [mul_div_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hwN_le (norm_nonneg _)) (norm_nonneg _)
    _ ≤ C₀ / (N : ℝ) := div_le_div_of_nonneg_right (by dsimp [C₀]; linarith) hNpos.le

/-- Combined damped quasimode estimate `‖(i ω_N - 𝒜_d) Z_N‖ ≤ C / √N` for sufficiently large
`N` when `a · χ = 0`. -/
theorem damped_quasimode_error {β : ℝ} (hβ : 0 < β)
    {a b χ : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x) (hdisj : ∀ x, a x * χ x = 0) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖(Complex.I * (omega β (N : ℤ) : ℂ)) • quasimode hβ hχ N -
          dampedOp hβ a b ⟨quasimode hβ hχ N,
            (dampedOp_domain hβ a b).symm ▸ quasimode_mem_domain hβ hχ N⟩‖ ≤
        C / √(N : ℝ) := by
  rcases conservative_quasimode_error hβ hχ with ⟨C₁, hC₁, N₁, h1⟩
  rcases damping_quasimode_error hβ ha hb hχ hdisj with ⟨C₂, hC₂, N₂, h2⟩
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hsqrt_le : √(N : ℝ) ≤ (N : ℝ) := by
    have h1 : 1 ≤ √(N : ℝ) := by simpa using Real.sqrt_le_sqrt hN_ge1
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (N : ℝ))]
  have hsplit :
      (Complex.I * (omega β (N : ℤ) : ℂ)) • quasimode hβ hχ N -
          dampedOp hβ a b ⟨quasimode hβ hχ N,
            (dampedOp_domain hβ a b).symm ▸ quasimode_mem_domain hβ hχ N⟩ =
        ((Complex.I * (omega β (N : ℤ) : ℂ)) • quasimode hβ hχ N -
            conservativeOp hβ ⟨quasimode hβ hχ N, quasimode_mem_domain hβ hχ N⟩) +
          dampingOp hβ a b (quasimode hβ hχ N) := by
    rw [dampedOp_apply]; abel
  rw [hsplit]
  calc
    ‖((Complex.I * (omega β (N : ℤ) : ℂ)) • quasimode hβ hχ N -
          conservativeOp hβ ⟨quasimode hβ hχ N, quasimode_mem_domain hβ hχ N⟩) +
        dampingOp hβ a b (quasimode hβ hχ N)‖
      ≤ C₁ / √(N : ℝ) + C₂ / (N : ℝ) :=
        (norm_add_le _ _).trans (add_le_add (h1 N hN1) (h2 N hN2))
    _ ≤ C₁ / √(N : ℝ) + C₂ / √(N : ℝ) :=
        add_le_add le_rfl
          (div_le_div_of_nonneg_left hC₂.le (Real.sqrt_pos.mpr (by linarith)) hsqrt_le)
    _ = (C₁ + C₂) / √(N : ℝ) := (add_div _ _ _).symm

end Papers.arxiv_2608_25226
