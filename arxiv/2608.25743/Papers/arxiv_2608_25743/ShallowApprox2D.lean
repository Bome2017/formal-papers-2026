module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2608_25743.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2608_25743.ShallowApprox1D
import Papers.arxiv_2608_25743.ShallowKernel
import Papers.arxiv_2608_25743.SigmoidDeconv

/-!
# Shallow Two-Dimensional Approximation (`d = 2, q = 0, 0 < p ≤ 1, L = 1`)

Proves the 2D shallow boundary case (`d = 2`, `0 < p ≤ 1`, `L = 1`) of Lemma 1
from `arXiv:2608.25743v1` via compactly-supported `p`-Hölder extension, 2D bandlimited
convolution with `psi2`, polar periodic trapezoidal quadrature, and `deconv_sigmoid_approx_1D`.
All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_25743

open Filter MeasureTheory Set
open Real (cos sin exp log sigmoid)
open Complex (I)
open scoped BigOperators FourierTransform Real RealInnerProductSpace Topology

local notation "eC" => Complex.exp
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable def dirDot (θ : ℝ) (x : E2) : ℝ := cos θ * x 0 + sin θ * x 1
private noncomputable def radWeight (k' ρ : ℝ) : ℝ := (1 - (ρ / k') ^ 2) ^ 4 * ρ
private noncomputable def eDir (ξ θ : ℝ) (x : E2) : ℂ := eC (2 * π * I * ξ * dirDot θ x)
private noncomputable def bump2D (αbar : ℝ) (x : E2) : ℝ :=
  max 0 (min 1 (αbar + 1 - max |x 0| |x 1|))

private lemma norm_eDir (ξ θ : ℝ) (x : E2) : ‖eDir ξ θ x‖ = 1 := by
  dsimp only [eDir]; rw [Complex.norm_exp]; simp

private lemma eDir_sub (ξ θ : ℝ) (x y : E2) : eDir ξ θ (x - y) = eDir (-ξ) θ y * eDir ξ θ x := by
  dsimp only [eDir, dirDot]; rw [← Complex.exp_add]; congr 1
  simp only [PiLp.sub_apply]; push_cast; ring

private lemma integral_finset_sum_c {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hs : ∀ t : Finset ι, (∀ j ∈ t, Integrable (f j) μ) →
      Integrable (fun x ↦ ∑ j ∈ t, f j x) μ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t hat iht =>
      intro ht; simp_rw [Finset.sum_insert hat]
      exact (ht a (Finset.mem_insert_self a t)).add
        (iht fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s)) (hs s hc), ih hc]

private lemma continuous_psi2' : Continuous psi2 := by
  have hcomp : Continuous (fun z : E2 ↦ (psi2 z : ℂ)) := by
    rw [show (fun z : E2 ↦ (psi2 z : ℂ)) = 𝓕⁻ (fun ξ : E2 ↦ (psiHat2 ξ : ℂ)) from
      funext psi2_eq_fourierInv]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner.neg psiHat2_integrable.ofReal
  exact Complex.continuous_re.comp hcomp

/-! ### 1. Compactly-Supported `p`-Hölder Extension in 2D -/

private lemma abs_bump2D_sub_le (αbar : ℝ) (x z : E2) :
    |bump2D αbar x - bump2D αbar z| ≤ ‖x - z‖ := by
  have hc : ∀ i : Fin 2, abs (|x i| - |z i|) ≤ ‖x - z‖ := fun i ↦
    (abs_abs_sub_abs_le_abs_sub (x i) (z i)).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) i)
  have hmx : abs (max |x 0| |x 1| - max |z 0| |z 1|) ≤ ‖x - z‖ := by
    have h1 := abs_le.mp (hc 0); have h2 := abs_le.mp (hc 1); rw [abs_le]
    exact ⟨by linarith [max_le (show |z 0| ≤ max |x 0| |x 1| + ‖x - z‖ by
        linarith [le_max_left |x 0| |x 1|]) (show |z 1| ≤ max |x 0| |x 1| + ‖x - z‖ by
        linarith [le_max_right |x 0| |x 1|])],
      by linarith [max_le (show |x 0| ≤ max |z 0| |z 1| + ‖x - z‖ by
        linarith [le_max_left |z 0| |z 1|]) (show |x 1| ≤ max |z 0| |z 1| + ‖x - z‖ by
        linarith [le_max_right |z 0| |z 1|])]⟩
  have hmin : ∀ a b c : ℝ, |min a b - min a c| ≤ |b - c| := fun a b c ↦ by
    have hm : ∀ u v : ℝ, min u v = -max (-u) (-v) := fun u v ↦ by
      rcases le_total u v with h | h
      · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
      · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
    rw [hm a b, hm a c, show -max (-a) (-b) - -max (-a) (-c) = max (-c) (-a) - max (-b) (-a) by
      rw [max_comm (-a) (-b), max_comm (-a) (-c)]; ring]
    exact (abs_max_sub_max_le_abs (-c) (-b) (-a)).trans_eq (by rw [show -c - -b = b - c by ring])
  calc |bump2D αbar x - bump2D αbar z|
      ≤ |min 1 (αbar + 1 - max |x 0| |x 1|) - min 1 (αbar + 1 - max |z 0| |z 1|)| := by
        simpa [bump2D, max_comm (0 : ℝ)] using abs_max_sub_max_le_abs
          (min 1 (αbar + 1 - max |x 0| |x 1|)) (min 1 (αbar + 1 - max |z 0| |z 1|)) 0
    _ ≤ |(αbar + 1 - max |x 0| |x 1|) - (αbar + 1 - max |z 0| |z 1|)| := hmin 1 _ _
    _ = abs (max |x 0| |x 1| - max |z 0| |z 1|) := by
        rw [show (αbar + 1 - max |x 0| |x 1|) - (αbar + 1 - max |z 0| |z 1|) =
          -(max |x 0| |x 1| - max |z 0| |z 1|) by ring, abs_neg]
    _ ≤ ‖x - z‖ := hmx

private lemma exists_compact_holder_ext {p C αbar : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hC : 0 < C)
    {m : E2 → ℝ} (hm : IsPSmooth p C m) :
    ∃ (f : E2 → ℝ) (B_m C_f : ℝ), 0 ≤ B_m ∧ 0 < C_f ∧ Continuous f ∧
      (∀ x ∈ closedCube 2 αbar, f x = m x) ∧ (∀ x, x ∉ closedCube 2 (αbar + 1) → f x = 0) ∧
      (∀ x, |f x| ≤ B_m) ∧ (∀ x z, |f x - f z| ≤ C_f * ‖x - z‖ ^ p) := by
  obtain ⟨B_m, hBm0, hBm⟩ := hm.exists_bound_on_closedCube (αbar + 1)
  have hm_h : ∀ x z : E2, |m x - m z| ≤ C * ‖x - z‖ ^ p := fun x z ↦ by
    have hord : smoothOrder p = 0 := by simpa using smoothOrder_eq_of_add (q := 0) hp0 hp1
    have h2 := hm.2; rw [hord, smoothFrac_def, hord, Nat.cast_zero, sub_zero] at h2
    simpa [iteratedFDeriv_zero_apply] using h2 Fin.elim0 x z
  have hb01 : ∀ u, 0 ≤ bump2D αbar u ∧ bump2D αbar u ≤ 1 := fun u ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hb1 : ∀ x ∈ closedCube 2 αbar, bump2D αbar x = 1 := fun x hx ↦ by
    have hmx := max_le (mem_closedCube_iff_abs_le.mp hx 0) (mem_closedCube_iff_abs_le.mp hx 1)
    simp only [bump2D, min_eq_left (by linarith : (1 : ℝ) ≤ αbar + 1 - max |x 0| |x 1|),
      max_eq_right zero_le_one]
  have hb0 : ∀ x, x ∉ closedCube 2 (αbar + 1) → bump2D αbar x = 0 := fun x hx ↦ by
    rw [mem_closedCube_iff_abs_le] at hx; push Not at hx; obtain ⟨i, hi⟩ := hx
    have hmx : αbar + 1 < max |x 0| |x 1| := by
      fin_cases i
      · exact hi.trans_le (le_max_left _ _)
      · exact hi.trans_le (le_max_right _ _)
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hcb : Continuous (bump2D αbar) := continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).max
      (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)))))
  refine ⟨fun x ↦ bump2D αbar x * m x, B_m, C + B_m, hBm0, by linarith, hcb.mul hm.continuous,
    fun x hx ↦ by simp [hb1 x hx], fun x hx ↦ by simp [hb0 x hx], fun x ↦ ?_, fun x z ↦ ?_⟩
  · by_cases hx : x ∈ closedCube 2 (αbar + 1)
    · rw [abs_mul, abs_of_nonneg (hb01 x).1]
      exact (mul_le_mul (hb01 x).2 (hBm x hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simp [hb0 x hx, hBm0]
  · have hbr : ∀ u v : E2, |bump2D αbar u - bump2D αbar v| ≤ ‖u - v‖ ^ p := fun u v ↦ by
      by_cases hle : ‖u - v‖ ≤ 1
      · by_cases h0 : ‖u - v‖ = 0
        · rw [norm_eq_zero, sub_eq_zero] at h0; subst h0; simp [Real.zero_rpow hp0.ne']
        · have hrp := Real.rpow_le_rpow_of_exponent_ge
            (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hle hp1
          rw [Real.rpow_one] at hrp; exact (abs_bump2D_sub_le αbar u v).trans hrp
      · push Not at hle
        have hrp := Real.rpow_le_rpow zero_le_one hle.le hp0.le; rw [Real.one_rpow] at hrp
        exact (abs_le.mpr ⟨by linarith [(hb01 u).1, (hb01 v).2],
          by linarith [(hb01 u).2, (hb01 v).1]⟩).trans hrp
    have hstep : ∀ u v : E2, v ∈ closedCube 2 (αbar + 1) →
        |bump2D αbar u * m u - bump2D αbar v * m v| ≤ (C + B_m) * ‖u - v‖ ^ p := fun u v hv ↦ by
      rw [show bump2D αbar u * m u - bump2D αbar v * m v =
        bump2D αbar u * (m u - m v) + (bump2D αbar u - bump2D αbar v) * m v by ring]
      have h1 : |bump2D αbar u * (m u - m v)| ≤ C * ‖u - v‖ ^ p := by
        rw [abs_mul, abs_of_nonneg (hb01 u).1]
        exact (mul_le_mul (hb01 u).2 (hm_h u v) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : |(bump2D αbar u - bump2D αbar v) * m v| ≤ B_m * ‖u - v‖ ^ p := by
        rw [abs_mul, mul_comm B_m]
        exact mul_le_mul (hbr u v) (hBm v hv) (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      exact (abs_add_le _ _).trans (by linarith)
    by_cases hz : z ∈ closedCube 2 (αbar + 1)
    · exact hstep x z hz
    · by_cases hx : x ∈ closedCube 2 (αbar + 1)
      · rw [abs_sub_comm, norm_sub_rev]; exact hstep z x hx
      · simp only [hb0 x hx, hb0 z hz, zero_mul, sub_self, abs_zero]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

/-! ### 2. Two-Dimensional Radial Bandlimited Convolution Error -/

private lemma conv2D_approx_bound {p B_m C_f k' : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hk' : 0 < k')
    {f : E2 → ℝ} (hf_cont : Continuous f) (hf_bd : ∀ x, |f x| ≤ B_m)
    (hf_hold : ∀ x z, |f x - f z| ≤ C_f * ‖x - z‖ ^ p) (x : E2) :
    |f x - ∫ y : E2, f y * (k' ^ 2 * psi2 (k' • (x - y)))| ≤
      (C_f * ∫ u : E2, ‖u‖ ^ p * |psi2 u|) / k' ^ p := by
  have hsub : ∫ y : E2, f y * (k' ^ 2 * psi2 (k' • (x - y))) =
      ∫ u : E2, f (x - k'⁻¹ • u) * psi2 u := by
    let φ : E2 → ℝ := fun u ↦ f (x - k'⁻¹ • u) * (k' ^ 2 * psi2 u)
    have h1 : (fun y : E2 ↦ f y * (k' ^ 2 * psi2 (k' • (x - y)))) = fun y ↦ φ (k' • (x - y)) :=
      funext fun y ↦ by simp only [φ, smul_smul, inv_mul_cancel₀ hk'.ne', one_smul, sub_sub_cancel]
    have hneg : ∫ z : E2, φ (k' • (-z)) = ∫ z : E2, φ (k' • z) := by
      simpa only [finrank_euclideanSpace_fin, neg_one_smul, neg_one_sq, inv_one, abs_one,
        one_smul] using Measure.integral_comp_smul (μ := volume) (fun z : E2 ↦ φ (k' • z)) (-1 : ℝ)
    have htr : ∫ y : E2, φ (k' • (x - y)) = ∫ z : E2, φ (k' • z) := by
      rw [← hneg, ← integral_add_left_eq_self (fun z : E2 ↦ φ (k' • (-z))) (-x)]
      congr 1; ext y; simp only [neg_add, neg_neg, sub_eq_add_neg, add_comm]
    rw [h1, htr, Measure.integral_comp_smul_of_nonneg (μ := volume) (hR := hk'.le),
      finrank_euclideanSpace_fin, smul_eq_mul, ← integral_const_mul]
    congr 1; ext u; simp only [φ]; field_simp [hk'.ne']
  have hint2 : Integrable (fun u : E2 ↦ f (x - k'⁻¹ • u) * psi2 u) :=
    (integrable_psi2.abs.const_mul B_m).mono'
      ((hf_cont.comp (by fun_prop)).mul continuous_psi2').aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hf_bd _) (abs_nonneg _))
  rw [hsub, show f x = ∫ u : E2, f x * psi2 u by rw [integral_const_mul, integral_psi2, mul_one],
    ← integral_sub (integrable_psi2.const_mul (f x)) hint2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((integrable_rpow_norm_mul_abs_psi2 hp0.le hp1).const_mul (C_f / k' ^ p))
    (Eventually.of_forall fun u ↦ ?_)).trans_eq (by rw [integral_const_mul]; ring)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]; have hd := hf_hold x (x - k'⁻¹ • u)
  rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk'),
    Real.mul_rpow (inv_nonneg.mpr hk'.le) (norm_nonneg u), Real.inv_rpow hk'.le] at hd
  have hstep : |f x - f (x - k'⁻¹ • u)| ≤ (C_f / k' ^ p) * ‖u‖ ^ p := by
    linarith [show C_f * ((k' ^ p)⁻¹ * ‖u‖ ^ p) = (C_f / k' ^ p) * ‖u‖ ^ p by ring]
  exact (mul_le_mul_of_nonneg_right hstep (abs_nonneg _)).trans_eq (by ring)

/-! ### 3. Polar Representation, Angular Quadrature, and Fubini Swap -/

private lemma cos_sin_dot_eq_norm_cos (w : E2) (θ : ℝ) :
    dirDot θ w = ‖w‖ * cos (θ - Complex.arg ((w 0 : ℂ) + (w 1 : ℂ) * I)) := by
  let z : ℂ := (w 0 : ℂ) + (w 1 : ℂ) * I
  have hzn : ‖z‖ = ‖w‖ := by
    have hsq : ‖z‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [z, Real.norm_eq_abs, sq]
    nlinarith [norm_nonneg z, norm_nonneg w]
  have hre : ‖z‖ * cos z.arg = w 0 := by simp [z]
  have him : ‖z‖ * sin z.arg = w 1 := by simp [z]
  rw [dirDot, ← hzn, Real.cos_sub]; linear_combination -cos θ * hre - sin θ * him

private lemma volume_real_closedCube_two {α : ℝ} (hα : 0 ≤ α) :
    volume.real (closedCube 2 α) = (2 * α) ^ 2 := by
  let e : E2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))
  have hpre : closedCube 2 α = e ⁻¹' (Icc (-α) α ×ˢ Icc (-α) α) := by
    ext x; simp only [mem_closedCube_iff, mem_preimage, mem_prod, e, MeasurableEquiv.trans_apply,
      MeasurableEquiv.finTwoArrow_apply, MeasurableEquiv.toLp_symm_apply]
    exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [Measure.real, hpre, he.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ α - -α)]; ring

private lemma abs_radWeight_le {k' ρ : ℝ} (hk' : 0 < k') (hρ0 : 0 ≤ ρ) (hρk : ρ ≤ k') :
    ‖(radWeight k' ρ : ℂ)‖ ≤ k' := by
  have hrat : (ρ / k') ^ 2 ≤ 1 := by rw [div_pow, div_le_one (by positivity)]; nlinarith
  rw [Complex.norm_real, Real.norm_eq_abs, radWeight, abs_of_nonneg (by positivity)]
  exact (mul_le_mul (pow_le_one₀ (by linarith) (by nlinarith)) hρk hρ0 zero_le_one).trans_eq
    (one_mul _)

private lemma scaled_psi2_polar {k' : ℝ} (hk' : 0 < k') (w : E2) :
    ((k' ^ 2 * psi2 (k' • w) : ℝ) : ℂ) =
      ∫ ρ in (0 : ℝ)..k', (radWeight k' ρ : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), eDir ρ θ w := by
  let e : E2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))
  have hscale : ((k' ^ 2 * psi2 (k' • w) : ℝ) : ℂ) =
      ∫ η : E2, eC (↑(2 * π * inner ℝ η w) * I) * (psiHat2 (k'⁻¹ • η) : ℂ) := by
    rw [Complex.ofReal_mul, psi2_eq_fourierInv, Real.fourierInv_eq', ← Complex.real_smul]
    have hsm := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (f := fun ξ : E2 ↦ eC (↑(2 * π * inner ℝ ξ (k' • w)) * I) • (psiHat2 ξ : ℂ))
      (R := k'⁻¹) (hR := inv_nonneg.mpr hk'.le)
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv] at hsm; rw [← hsm]; congr 1; ext η
    rw [smul_eq_mul, real_inner_smul_left, real_inner_smul_right]; congr 2; push_cast
    field_simp [hk'.ne']
  let G : ℝ × ℝ → ℂ := fun p ↦ eC (↑(2 * π * (p.1 * w 0 + p.2 * w 1)) * I) *
    ((if p.1 ^ 2 + p.2 ^ 2 ≤ k' ^ 2 then (1 - (p.1 ^ 2 + p.2 ^ 2) / k' ^ 2) ^ 4 else 0 : ℝ) : ℂ)
  have hG_eq : ∀ p : ℝ × ℝ, eC (↑(2 * π * inner ℝ (e.symm p) w) * I) *
      (psiHat2 (k'⁻¹ • e.symm p) : ℂ) = G p := fun p ↦ by
    have hnsq : ‖e.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e, MeasurableEquiv.finTwoArrow, Real.norm_eq_abs, sq_abs]
    have hinn : inner ℝ (e.symm p) w = p.1 * w 0 + p.2 * w 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [e, MeasurableEquiv.finTwoArrow, mul_comm]
    have hsc : ‖k'⁻¹ • e.symm p‖ ^ 2 = (p.1 ^ 2 + p.2 ^ 2) / k' ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk'), mul_pow, inv_pow, hnsq,
        div_eq_inv_mul]
    have hle : ‖k'⁻¹ • e.symm p‖ ≤ 1 ↔ p.1 ^ 2 + p.2 ^ 2 ≤ k' ^ 2 := by
      rw [show (‖k'⁻¹ • e.symm p‖ ≤ 1) ↔ ‖k'⁻¹ • e.symm p‖ ^ 2 ≤ 1 by
        constructor <;> (intro h; nlinarith [norm_nonneg (k'⁻¹ • e.symm p)]), hsc,
        div_le_one (by positivity)]
    dsimp only [G]; simp only [psiHat2_def, hle, hsc, hinn]
  rw [hscale, ← he.symm.integral_comp', show (∫ p : ℝ × ℝ, _) = ∫ p : ℝ × ℝ, G p from by
      congr 1; ext p; exact hG_eq p, ← integral_comp_polarCoord_symm]
  let H : ℝ × ℝ → ℂ := fun q ↦ (radWeight k' q.1 : ℂ) * eDir q.1 q.2 w
  have hpol_eq : ∀ q : ℝ × ℝ, q ∈ polarCoord.target →
      q.1 • G (polarCoord.symm q) = if q.1 ≤ k' then H q else 0 := fun q hq ↦ by
    have hq1 : 0 < q.1 := hq.1
    have hsq : (q.1 * cos q.2) ^ 2 + (q.1 * sin q.2) ^ 2 = q.1 ^ 2 := by
      linear_combination q.1 ^ 2 * Real.cos_sq_add_sin_sq q.2
    have hle : q.1 ^ 2 ≤ k' ^ 2 ↔ q.1 ≤ k' := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [show polarCoord.symm q = (q.1 * cos q.2, q.1 * sin q.2) from rfl]
    dsimp only [G, H, eDir]; simp only [hsq, hle, Complex.real_smul]; split_ifs
    · rw [show 2 * π * (q.1 * cos q.2 * w 0 + q.1 * sin q.2 * w 1) = 2 * π * q.1 * dirDot q.2 w by
          dsimp only [dirDot]; ring,
        show ↑(2 * π * q.1 * dirDot q.2 w) * I = 2 * (π : ℂ) * I * q.1 * dirDot q.2 w by
          push_cast; ring,
        show (q.1 : ℂ) * (eC _ * (((1 - q.1 ^ 2 / k' ^ 2) ^ 4 : ℝ) : ℂ)) =
          (((1 - (q.1 / k') ^ 2) ^ 4 * q.1 : ℝ) : ℂ) * eC _ by rw [div_pow]; push_cast; ring]; rfl
    · simp
  have hH_int : IntegrableOn H (Ioc 0 k' ×ˢ Ioo (-π) π) (volume.prod volume) := by
    have hfin : (volume.prod volume) (Ioc (0 : ℝ) k' ×ˢ Ioo (-π) π) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioo_lt_top
    have hcH : Continuous H := by dsimp only [H, radWeight, eDir, dirDot]; fun_prop
    refine (integrableOn_const (hs := hfin.ne) (C := k')).mono' hcH.aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioo)).mpr
        (Eventually.of_forall fun q hq ↦ by
          dsimp only [H]; rw [norm_mul, norm_eDir,
            mul_one]; exact abs_radWeight_le hk' hq.1.1.le hq.1.2))
  have hrestrict : ∫ q in polarCoord.target, q.1 • G (polarCoord.symm q) =
      ∫ q in Ioc 0 k' ×ˢ Ioo (-π) π, H q := by
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpol_eq]
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      polarCoord.open_target.measurableSet.nullMeasurableSet
      (Set.prod_mono Ioc_subset_Ioi_self Subset.rfl) ?_).trans
      (setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo) fun q hq ↦ by simp [hq.1.2])
    filter_upwards with q hq; simp [show ¬q.1 ≤ k' from fun hle ↦ hq.2 ⟨⟨hq.1.1, hle⟩, hq.1.2⟩]
  rw [hrestrict, Measure.volume_eq_prod, setIntegral_prod H hH_int,
    ← intervalIntegral.integral_of_le hk'.le]
  refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  simp_rw [H, intervalIntegral.integral_const_mul]; congr 1
  have hper : Function.Periodic (fun θ : ℝ ↦ eDir ρ θ w) (2 * π) := fun θ ↦ by
    simp only [eDir, dirDot, Real.cos_add_two_pi, Real.sin_add_two_pi]
  simpa [show -π + 2 * π = π by ring, zero_add] using hper.intervalIntegral_add_eq (-π) 0

private lemma scaled_psi2_quadrature_err {k' R_w : ℝ} {M : ℕ} (hk' : 0 < k') (hM : 1 ≤ M)
    {w : E2} (hw : ‖w‖ ≤ R_w) (hM_lb : 4 * exp 1 * (2 * π * R_w * k') ≤ (M : ℝ)) :
    ‖((k' ^ 2 * psi2 (k' • w) : ℝ) : ℂ) -
      ∫ ρ in (0 : ℝ)..k', (radWeight k' ρ : ℂ) * ((2 * π / (M : ℂ)) * ∑ j : Fin M,
        eDir ρ (2 * π * (j : ℝ) / (M : ℝ)) w)‖ ≤ 4 * π * k' ^ 2 * (1 / 2 : ℝ) ^ M := by
  let a : ℝ := Complex.arg ((w 0 : ℂ) + (w 1 : ℂ) * I)
  have h2pi_ne : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * π).ne'
  have hcL : Continuous fun ρ : ℝ ↦ (radWeight k' ρ : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), eDir ρ θ w :=
    (by dsimp only [radWeight]; fun_prop : Continuous fun ρ : ℝ ↦ (radWeight k' ρ : ℂ)).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by dsimp only [eDir, dirDot]; fun_prop) 0 (2 * π))
  have hcR : Continuous fun ρ : ℝ ↦ (radWeight k' ρ : ℂ) * ((2 * π / (M : ℂ)) *
      ∑ j : Fin M, eDir ρ (2 * π * (j : ℝ) / (M : ℝ)) w) := by
    dsimp only [radWeight, eDir, dirDot]; fun_prop
  rw [scaled_psi2_polar hk' w,
    ← intervalIntegral.integral_sub (hcL.intervalIntegrable _ _) (hcR.intervalIntegrable _ _)]
  have hpt : ∀ ρ ∈ uIoc (0 : ℝ) k', ‖(radWeight k' ρ : ℂ) * (∫ θ in (0 : ℝ)..(2 * π), eDir ρ θ w) -
      (radWeight k' ρ : ℂ) * ((2 * π / (M : ℂ)) * ∑ j : Fin M,
        eDir ρ (2 * π * (j : ℝ) / (M : ℝ)) w)‖ ≤ 4 * π * k' * (1 / 2 : ℝ) ^ M := fun ρ hρ ↦ by
    rw [uIoc_of_le hk'.le] at hρ; have hρ0 : 0 ≤ ρ := hρ.1.le; rw [← mul_sub, norm_mul]
    set z : ℝ := 2 * π * ρ * ‖w‖
    have hMz : 4 * exp 1 * |z| ≤ (M : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (show z ≤ 2 * π * R_w * k' by
        calc 2 * π * ρ * ‖w‖ ≤ 2 * π * k' * R_w := by gcongr; exact hρ.2
          _ = 2 * π * R_w * k' := by ring) (by positivity)).trans hM_lb
    have htrap := (trapezoid_exp_cos_error hM z a).trans (trapezoid_exp_cos_error_le hM hMz)
    have harg : ∀ θ : ℝ, eDir ρ θ w = eC (I * z * cos (θ - a)) := fun θ ↦ by
      dsimp only [eDir]; rw [cos_sin_dot_eq_norm_cos w θ]; congr 1; dsimp only [z,
        a]; push_cast; ring
    have hdiff_le : ‖(∫ θ in (0 : ℝ)..(2 * π), eDir ρ θ w) -
        (2 * π / (M : ℂ)) * ∑ j : Fin M, eDir ρ (2 * π * (j : ℝ) / (M : ℝ)) w‖ ≤
        4 * π * (1 / 2 : ℝ) ^ M := by
      simp_rw [harg]
      rw [show (∫ θ in (0 : ℝ)..(2 * π), eC (I * z * cos (θ - a))) -
            (2 * π / (M : ℂ)) * ∑ j : Fin M, eC (I * z * cos (2 * π * (j : ℝ) / (M : ℝ) - a)) =
          (2 * π : ℂ) * ((2 * π : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), eC (I * z * cos (θ - a))) -
            (M : ℂ)⁻¹ * ∑ j : Fin M, eC (I * z * cos (2 * π * j / M - a))) by
          rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul, div_eq_mul_inv, mul_assoc],
        norm_mul, show ‖(2 * π : ℂ)‖ = 2 * π by
          rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
      nlinarith [Real.pi_pos]
    exact (mul_le_mul (abs_radWeight_le hk' hρ0 hρ.2) hdiff_le (norm_nonneg _) hk'.le).trans_eq
      (by ring)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq
    (by rw [sub_zero, abs_of_pos hk']; ring)

private noncomputable def angProfile (αbar k' θ : ℝ) (f : E2 → ℝ) (ξ : ℝ) : ℂ :=
  if 0 ≤ ξ then (∫ y in closedCube 2 (αbar + 1), (f y : ℂ) * eDir (-ξ) θ y) *
    (radWeight k' ξ : ℂ) else 0

private lemma angProfile_cont_and_bound {αbar B_m k' : ℝ} (hα : 1 ≤ αbar) (hBm0 : 0 ≤ B_m)
    (hk' : 0 < k') {f : E2 → ℝ} (hf_cont : Continuous f) (hf_bd : ∀ y, |f y| ≤ B_m) (θ : ℝ) :
    Continuous (angProfile αbar k' θ f) ∧
    ∀ ξ ∈ Icc (-k') k', ‖angProfile αbar k' θ f ξ‖ ≤ ((2 * αbar + 2) ^ 2 * B_m) * k' := by
  set S : Set E2 := closedCube 2 (αbar + 1)
  have hS_fin : volume S < ⊤ := (isCompact_closedCube 2 (αbar + 1)).measure_lt_top
  have hS_vol : volume.real S = (2 * αbar + 2) ^ 2 := by
    simpa [S, show 2 * (αbar + 1) = 2 * αbar + 2 by ring] using
      volume_real_closedCube_two (by linarith : 0 ≤ αbar + 1)
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hS_fin]⟩
  have hcont_pos : Continuous fun ξ : ℝ ↦
      (∫ y in S, (f y : ℂ) * eDir (-ξ) θ y) * (radWeight k' ξ : ℂ) :=
    (continuous_of_dominated (μ := volume.restrict S)
      (F := fun ξ y ↦ (f y : ℂ) * eDir (-ξ) θ y) (bound := fun _ ↦ B_m)
      (fun ξ ↦ ((Complex.continuous_ofReal.comp hf_cont).mul
        (by dsimp only [eDir, dirDot]; fun_prop :
          Continuous fun y ↦ eDir (-ξ) θ y)).aestronglyMeasurable)
      (fun ξ ↦ Eventually.of_forall fun y ↦ by
        rw [norm_mul, norm_eDir, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hf_bd y)
      (integrable_const B_m)
      (Eventually.of_forall fun y ↦ by
        dsimp only [eDir, dirDot]; fun_prop)).mul
      (by dsimp only [radWeight]; fun_prop)
  refine ⟨Continuous.if_le hcont_pos continuous_const continuous_const continuous_id
    fun ξ hξ ↦ by simp [← hξ, radWeight], fun ξ hξ ↦ ?_⟩
  dsimp only [angProfile]; split_ifs with h0
  · have hint_le : ‖∫ y in S, (f y : ℂ) * eDir (-ξ) θ y‖ ≤ (2 * αbar + 2) ^ 2 * B_m :=
      (norm_setIntegral_le_of_norm_le_const hS_fin fun y _ ↦ by
        rw [norm_mul, norm_eDir, mul_one, Complex.norm_real,
          Real.norm_eq_abs]; exact hf_bd y).trans_eq
        (by rw [hS_vol]; ring)
    rw [norm_mul]
    exact mul_le_mul hint_le (abs_radWeight_le hk' h0 hξ.2) (norm_nonneg _) (by positivity)
  · rw [norm_zero]; positivity

private lemma conv2D_angular_fubini_err {αbar B_m k' : ℝ} {M : ℕ} (hα : 1 ≤ αbar) (hBm0 : 0 ≤ B_m)
    (hk' : 0 < k') (hM : 1 ≤ M) (hM_lb : 4 * exp 1 * (2 * π * (3 * αbar + 2) * k') ≤ (M : ℝ))
    {f : E2 → ℝ} (hf_cont : Continuous f) (hf_supp : ∀ y, y ∉ closedCube 2 (αbar + 1) → f y = 0)
    (hf_bd : ∀ y, |f y| ≤ B_m) {x : E2} (hx : x ∈ closedCube 2 αbar) :
    let θ : Fin M → ℝ := fun j ↦ 2 * π * (j : ℝ) / (M : ℝ)
    |(∫ y : E2, f y * (k' ^ 2 * psi2 (k' • (x - y)))) - (2 * π / (M : ℝ)) * ∑ j : Fin M,
        (∫ ξ in (-k')..k', angProfile αbar k' (θ j) f ξ * eDir ξ (θ j) x).re| ≤
      4 * π * ((2 * αbar + 2) ^ 2 * B_m) * k' ^ 2 * (1 / 2 : ℝ) ^ M := by
  intro θ; set S : Set E2 := closedCube 2 (αbar + 1)
  have hS_comp : IsCompact S := isCompact_closedCube 2 (αbar + 1)
  have hS_fin : volume S < ⊤ := hS_comp.measure_lt_top
  have hS_vol : volume.real S = (2 * αbar + 2) ^ 2 := by
    simpa [S, show 2 * (αbar + 1) = 2 * αbar + 2 by ring] using
      volume_real_closedCube_two (by linarith : 0 ≤ αbar + 1)
  have hgK_eq : ((∫ y : E2, f y * (k' ^ 2 * psi2 (k' • (x - y))) : ℝ) : ℂ) =
      ∫ y in S, (f y : ℂ) * ((k' ^ 2 * psi2 (k' • (x - y)) : ℝ) : ℂ) := by
    have hsupp := (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := S)
      (f := fun y : E2 ↦ f y * (k' ^ 2 * psi2 (k' • (x - y))))
      fun y hy ↦ by simp [hf_supp y hy]).symm
    have hint_r : IntegrableOn (fun y ↦ f y * (k' ^ 2 * psi2 (k' • (x - y)))) S :=
      (hf_cont.mul (continuous_const.mul
        (continuous_psi2'.comp (by fun_prop)))).continuousOn.integrableOn_compact hS_comp
    rw [hsupp, show ((∫ y in S, f y * (k' ^ 2 * psi2 (k' • (x - y))) : ℝ) : ℂ) =
        Complex.ofRealCLM (∫ y in S, f y * (k' ^ 2 * psi2 (k' • (x - y)))) from rfl,
      ← Complex.ofRealCLM.integral_comp_comm hint_r]; simp [Complex.ofRealCLM_apply]
  let Q : E2 → ℂ := fun y ↦ ∫ ρ in (0 : ℝ)..k', (radWeight k' ρ : ℂ) * ((2 * π / (M : ℂ)) *
    ∑ j : Fin M, eDir ρ (θ j) (x - y))
  have hQ_fubini : ∫ y in S, (f y : ℂ) * Q y = ((2 * π / (M : ℝ) : ℝ) : ℂ) * ∑ j : Fin M,
      ∫ ξ in (-k')..k', angProfile αbar k' (θ j) f ξ * eDir ξ (θ j) x := by
    have hQ_eq : ∀ y : E2, (f y : ℂ) * Q y = ∑ j : Fin M, ((2 * π / (M : ℝ) : ℝ) : ℂ) *
        ∫ ρ in Ioc (0 : ℝ) k', (f y : ℂ) * (radWeight k' ρ : ℂ) *
          eDir (-ρ) (θ j) y * eDir ρ (θ j) x := fun y ↦ by
      dsimp only [Q]; rw [intervalIntegral.integral_of_le hk'.le]
      have hsum_in : ∫ ρ in Ioc (0 : ℝ) k', (radWeight k' ρ : ℂ) * ((2 * π / (M : ℂ)) *
            ∑ j : Fin M, eDir ρ (θ j) (x - y)) = (2 * π / (M : ℂ)) * ∑ j : Fin M,
            ∫ ρ in Ioc (0 : ℝ) k', (radWeight k' ρ : ℂ) * eDir ρ (θ j) (x - y) := by
        rw [← integral_finset_sum_c _ _ fun j _ ↦
          ((by dsimp only [radWeight, eDir, dirDot]; fun_prop :
            Continuous fun ρ : ℝ ↦ _).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self, ← integral_const_mul]
        congr 1; ext ρ; rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      rw [hsum_in, ← mul_assoc, mul_comm (f y : ℂ), mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (2 * π / (M : ℂ)) = ((2 * π / (M : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← integral_const_mul]; congr 1; congr 1; ext ρ; rw [eDir_sub]; ring
    simp_rw [hQ_eq]
    have hc_ker : ∀ j : Fin M, Continuous fun p : E2 × ℝ ↦ (f p.1 : ℂ) * (radWeight k' p.2 : ℂ) *
        eDir (-p.2) (θ j) p.1 * eDir p.2 (θ j) x := fun j ↦
      (((Complex.continuous_ofReal.comp (hf_cont.comp continuous_fst)).mul
        (by dsimp only [radWeight]; fun_prop)).mul (by dsimp only [eDir, dirDot]; fun_prop)).mul
        (by dsimp only [eDir, dirDot]; fun_prop)
    rw [integral_finset_sum_c _ _ fun j _ ↦ by
      simp_rw [← intervalIntegral.integral_of_le hk'.le]
      exact (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hc_ker j) 0 k')).continuousOn.integrableOn_compact hS_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [integral_const_mul]; congr 1
    rw [integral_integral_swap (by
      rw [Measure.prod_restrict]; exact ((hc_ker j).continuousOn.integrableOn_compact
        (hS_comp.prod isCompact_Icc)).mono_set (Set.prod_mono Subset.rfl Ioc_subset_Icc_self))]
    have hpc : Continuous fun ξ : ℝ ↦ angProfile αbar k' (θ j) f ξ * eDir ξ (θ j) x :=
      (angProfile_cont_and_bound hα hBm0 hk' hf_cont hf_bd (θ j)).1.mul
        (by dsimp only [eDir, dirDot]; fun_prop)
    have hsplit : ∫ ξ in (-k')..k', angProfile αbar k' (θ j) f ξ * eDir ξ (θ j) x =
        ∫ ξ in (0 : ℝ)..k', angProfile αbar k' (θ j) f ξ * eDir ξ (θ j) x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hpc.intervalIntegrable (-k') 0) (hpc.intervalIntegrable 0 k')]
      have hz : ∫ ξ in (-k')..(0 : ℝ), angProfile αbar k' (θ j) f ξ * eDir ξ (θ j) x = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_
        rcases lt_or_eq_of_le hξ.2 with hlt | rfl
        · simp [angProfile, not_le.mpr hlt]
        · simp [angProfile, radWeight]
      rw [hz, zero_add]
    rw [hsplit, intervalIntegral.integral_of_le hk'.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ ?_
    simp only [angProfile, hρ.1.le, ↓reduceIte, ← integral_mul_const]; congr 1; ext y; ring
  have hnorm_diff : ‖((∫ y : E2, f y * (k' ^ 2 * psi2 (k' • (x - y))) : ℝ) : ℂ) -
      ((2 * π / (M : ℝ) : ℝ) : ℂ) * ∑ j : Fin M, ∫ ξ in (-k')..k',
        angProfile αbar k' (θ j) f ξ * eDir ξ (θ j) x‖ ≤
      4 * π * ((2 * αbar + 2) ^ 2 * B_m) * k' ^ 2 * (1 / 2 : ℝ) ^ M := by
    rw [hgK_eq, ← hQ_fubini]
    have hintL : IntegrableOn (fun y ↦ (f y : ℂ) * ((k' ^ 2 * psi2 (k' • (x - y)) : ℝ) : ℂ)) S :=
      ((Complex.continuous_ofReal.comp hf_cont).mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_psi2'.comp
          (by fun_prop))))).continuousOn.integrableOn_compact hS_comp
    have hintR : IntegrableOn (fun y ↦ (f y : ℂ) * Q y) S :=
      ((Complex.continuous_ofReal.comp hf_cont).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (by dsimp only [radWeight, eDir,
            dirDot]; fun_prop) 0 k')).continuousOn.integrableOn_compact
        hS_comp
    rw [← integral_sub hintL hintR]
    refine (norm_setIntegral_le_of_norm_le_const (C := B_m * (4 * π * k' ^ 2 * (1 / 2 : ℝ) ^ M))
      hS_fin fun y hy ↦ ?_).trans_eq (by rw [hS_vol]; ring)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hxy : ‖x - y‖ ≤ 3 * αbar + 2 := by
      have hx_n := norm_le_of_mem_closedCube (by linarith : 0 ≤ αbar) hx
      have hy_n := norm_le_of_mem_closedCube (by linarith : 0 ≤ αbar + 1) hy
      have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have : ‖x‖ ≤ (3 / 2 : ℝ) * αbar := hx_n.trans (by norm_num at hx_n ⊢; nlinarith)
      have : ‖y‖ ≤ (3 / 2 : ℝ) * (αbar + 1) := hy_n.trans (by norm_num at hy_n ⊢; nlinarith)
      exact (norm_sub_le x y).trans (by linarith)
    exact mul_le_mul (hf_bd y) (scaled_psi2_quadrature_err hk' hM hxy hM_lb) (norm_nonneg _) hBm0
  rw [show (∫ y : E2, f y * (k' ^ 2 * psi2 (k' • (x - y)))) - (2 * π / (M : ℝ)) * ∑ j : Fin M,
        (∫ ξ in (-k')..k', angProfile αbar k' (θ j) f ξ * eDir ξ (θ j) x).re =
      (((∫ y : E2, f y * (k' ^ 2 * psi2 (k' • (x - y))) : ℝ) : ℂ) -
        ((2 * π / (M : ℝ) : ℝ) : ℂ) * ∑ j : Fin M, ∫ ξ in (-k')..k',
          angProfile αbar k' (θ j) f ξ * eDir ξ (θ j) x).re by simp [Complex.re_sum]]
  exact (Complex.abs_re_le_norm _).trans hnorm_diff

/-! ### 4. Subnetwork Packing and Main Theorem `le1_shallow_dim2` -/

private noncomputable def singleNeuron2D {r : ℕ} (a0 a1 b out : ℝ) : WeightVec 2 1 r :=
  (WithLp.equiv 2 (WeightIdx 2 1 r → ℝ)).symm fun
    | .inputW i j => if i.1 = 0 then (if j.1 = 0 then a0 else a1) else 0
    | .inputB i => if i.1 = 0 then b else 0
    | .outputW k => if k.1 = 0 then out else 0
    | _ => 0

private lemma singleNeuron2D_inputW {r : ℕ} (a0 a1 b out : ℝ) (i : Fin r) (j : Fin 2) :
    singleNeuron2D (r := r) a0 a1 b out (.inputW i j) =
      if i.1 = 0 then (if j.1 = 0 then a0 else a1) else 0 := rfl
private lemma singleNeuron2D_inputB {r : ℕ} (a0 a1 b out : ℝ) (i : Fin r) :
    singleNeuron2D (r := r) a0 a1 b out (.inputB i) = if i.1 = 0 then b else 0 := rfl
private lemma singleNeuron2D_outputW {r : ℕ} (a0 a1 b out : ℝ) (k : Fin r) :
    singleNeuron2D (r := r) a0 a1 b out (.outputW k) = if k.1 = 0 then out else 0 := rfl

private lemma evalNet_singleNeuron2D {r : ℕ} (hr : 1 ≤ r) (a0 a1 b out : ℝ) (x : E2) :
    evalNet (singleNeuron2D (r := r) a0 a1 b out) x = out * sigmoid (a0 * x 0 + a1 * x 1 + b) := by
  rw [evalNet_eq_sum le_rfl]; let k0 : Fin r := ⟨0, hr⟩; rw [Finset.sum_eq_single k0]
  · simp [singleNeuron2D_inputW, singleNeuron2D_inputB, singleNeuron2D_outputW, k0,
    Fin.sum_univ_two]
  · intro k _ hk; simp [singleNeuron2D_outputW, show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ k0) h

private lemma sum_Icc_eq_sum_fin (N : ℕ) (F : ℤ → ℝ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F n = ∑ k : Fin (2 * N + 1), F ((k : ℤ) - (N : ℤ)) := by
  symm; refine Finset.sum_nbij (fun k : Fin (2 * N + 1) ↦ (k : ℤ) - (N : ℤ)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro k _; simp only [Finset.mem_Icc]; omega
  · intro k1 _ k2 _ h; dsimp only at h; exact Fin.ext (by omega)
  · intro n hn; simp only [Finset.mem_coe, Finset.mem_Icc] at hn
    exact ⟨⟨(n + (N : ℤ)).toNat, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp; omega⟩

private lemma half_pow_le_div_cube {K' M : ℕ} (hK' : 1 ≤ K') (hKM : K' ≤ M) :
    (1 / 2 : ℝ) ^ M ≤ 48 / (K' : ℝ) ^ 3 := by
  have hk' : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : ((K' : ℝ) * log 2) ^ 3 / 6 ≤ (2 : ℝ) ^ K' := by
    simpa [Nat.factorial, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
      Real.pow_div_factorial_le_exp (x := (K' : ℝ) * log 2) (by positivity) 3
  have hlb : (K' : ℝ) ^ 3 / 48 ≤ (2 : ℝ) ^ M := by
    have h2 : ((K' : ℝ) * (1 / 2)) ^ 3 / 6 ≤ ((K' : ℝ) * log 2) ^ 3 / 6 := by gcongr
    have hpow : (2 : ℝ) ^ K' ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hKM
    linarith [show ((K' : ℝ) * (1 / 2)) ^ 3 / 6 = (K' : ℝ) ^ 3 / 48 by ring]
  rw [one_div, inv_pow, le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ M))
  rw [inv_mul_cancel₀ (by positivity)] at this
  linarith [show ((2 : ℝ) ^ M)⁻¹ * ((K' : ℝ) ^ 3 / 48) =
    ((2 : ℝ) ^ M)⁻¹ * (K' : ℝ) ^ 3 / 48 by ring]

private lemma pack_sigmoid_subnetworks {r M N K : ℕ} (hr : 1 ≤ r)
    (hcard : M * (2 * (2 * N + 1)) ≤ K ^ 2) {η δ h B_w B_b B_out : ℝ} (hη : 0 < η)
    (hBw : 0 ≤ B_w) (hBb : 0 ≤ B_b) (hBout : 0 ≤ B_out) (hinv : η⁻¹ ≤ B_w)
    (θ : Fin M → ℝ) (c : Fin M → ℤ → ℝ)
    (hbias : ∀ (kn : Fin (2 * N + 1)) (b : Bool),
      |(-(((kn : ℤ) - (N : ℤ) : ℤ) : ℝ) * h + if b then δ else -δ) / η| ≤ B_b)
    (hout : ∀ (j : Fin M) (n : ℤ), |(2 * π / (M : ℝ)) * c j n| ≤ B_out) :
    ∃ wSub : Fin (K ^ 2) → WeightVec 2 1 r,
      (∀ s i j, |wSub s (.inputW i j)| ≤ B_w) ∧ (∀ s i, |wSub s (.inputB i)| ≤ B_b) ∧
      (∀ s k, |wSub s (.outputW k)| ≤ B_out) ∧
      ∀ x : E2, ∑ s : Fin (K ^ 2), evalNet (wSub s) x = (2 * π / (M : ℝ)) * ∑ j : Fin M,
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          c j n * (sigmoid ((dirDot (θ j) x - (n : ℝ) * h + δ) / η) -
            sigmoid ((dirDot (θ j) x - (n : ℝ) * h - δ) / η)) := by
  classical
  let e := Fintype.equivFin (Fin M × Fin (2 * N + 1) × Bool)
  have hle : Fintype.card (Fin M × Fin (2 * N + 1) × Bool) ≤ K ^ 2 := by
    simpa [Fintype.card_prod, mul_comm, mul_left_comm] using hcard
  let pack : Fin M × Fin (2 * N + 1) × Bool → Fin (K ^ 2) := fun p ↦ Fin.castLE hle (e p)
  have hpack : Function.Injective pack := (Fin.castLE_injective hle).comp e.injective
  let termNet : Fin M × Fin (2 * N + 1) × Bool → WeightVec 2 1 r := fun ⟨j, kn, b⟩ ↦
    let n : ℤ := (kn : ℤ) - (N : ℤ); let out : ℝ := (2 * π / (M : ℝ)) * c j n
    singleNeuron2D (cos (θ j) / η) (sin (θ j) / η)
      ((-(n : ℝ) * h + if b then δ else -δ) / η) (if b then out else -out)
  let wSub : Fin (K ^ 2) → WeightVec 2 1 r := fun s ↦
    if hs : ∃ p, pack p = s then termNet (Classical.choose hs) else 0
  refine ⟨wSub, fun s i j ↦ ?_, fun s i ↦ ?_, fun s k ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [wSub]; split_ifs with hs
    · rcases Classical.choose hs with ⟨j0, kn, b⟩
      dsimp only [termNet]; rw [singleNeuron2D_inputW]; split_ifs
      · rw [abs_div, abs_of_pos hη, div_eq_mul_inv]
        exact (mul_le_of_le_one_left (inv_nonneg.mpr hη.le) (Real.abs_cos_le_one _)).trans hinv
      · rw [abs_div, abs_of_pos hη, div_eq_mul_inv]
        exact (mul_le_of_le_one_left (inv_nonneg.mpr hη.le) (Real.abs_sin_le_one _)).trans hinv
      · simpa using hBw
    · simp [hBw]
  · dsimp only [wSub]; split_ifs with hs
    · rcases Classical.choose hs with ⟨j0, kn, b⟩
      dsimp only [termNet]; rw [singleNeuron2D_inputB]; by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte]; exact hbias kn b
      · simp only [hi, ↓reduceIte, abs_zero]; exact hBb
    · simp [hBb]
  · dsimp only [wSub]; split_ifs with hs
    · rcases Classical.choose hs with ⟨j0, kn, b⟩
      dsimp only [termNet]; rw [singleNeuron2D_outputW]; by_cases hk : k.1 = 0
      · simp only [hk, ↓reduceIte]
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true, abs_neg] <;> exact hout j0 _
      · simp only [hk, ↓reduceIte, abs_zero]; exact hBout
    · simp [hBout]
  · have hsub_eq : ∑ s : Fin (K ^ 2), evalNet (wSub s) x =
        ∑ s ∈ Finset.univ.image pack, evalNet (wSub s) x := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
      have hnot : ¬∃ p, pack p = s :=
        fun ⟨p, hp⟩ ↦ hs (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
      simp only [wSub, hnot, ↓reduceDIte, evalNet_eq_sum le_rfl]; simp
    have hchoose : ∀ p, wSub (pack p) = termNet p := fun p ↦ by
      have hex : ∃ q, pack q = pack p := ⟨p, rfl⟩
      simp only [wSub, hex, ↓reduceDIte]; rw [hpack (Classical.choose_spec hex)]
    rw [hsub_eq, Finset.sum_image (fun _ _ _ _ h ↦ hpack h)]
    simp_rw [hchoose]; rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type, sum_Icc_eq_sum_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kn _ ↦ ?_; rw [Fintype.sum_bool]
    simp only [termNet, evalNet_singleNeuron2D hr, ↓reduceIte, Bool.false_eq_true]
    set n : ℤ := (kn : ℤ) - (N : ℤ)
    rw [show cos (θ j) / η * x 0 + sin (θ j) / η * x 1 + (-(n : ℝ) * h + δ) / η =
        (dirDot (θ j) x - (n : ℝ) * h + δ) / η by dsimp only [dirDot]; ring,
      show cos (θ j) / η * x 0 + sin (θ j) / η * x 1 + (-(n : ℝ) * h + -δ) / η =
        (dirDot (θ j) x - (n : ℝ) * h - δ) / η by dsimp only [dirDot]; ring]; ring

private lemma le1_shallow_dim2_step {r K K' M N : ℕ} {p αbar B_m C_f C_err1 C_coef1 : ℝ}
    (hr : 1 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) (hα : 1 ≤ αbar) (hBm0 : 0 ≤ B_m)
    (hCerr1 : 0 < C_err1) (hCcoef1 : 0 < C_coef1) (hK' : 2 ≤ K') (hK'K : K' ≤ K)
    (hM_ge1 : 1 ≤ M) (hKM : K' ≤ M) (hcard : M * (2 * (2 * N + 1)) ≤ K ^ 2)
    (hM_lb : 4 * exp 1 * (2 * π * (3 * αbar + 2) * (K' : ℝ)) ≤ (M : ℝ))
    (hN_eq : N = Nat.ceil (20 * (2 * αbar + 2) * (K' : ℝ)))
    (hlog_lb : (2 * αbar + 4) * (4 * π ^ 2) + 1 ≤ log (K' : ℝ))
    {f m : E2 → ℝ} (hf_cont : Continuous f) (hf_eq : ∀ x ∈ closedCube 2 αbar, f x = m x)
    (hf_supp : ∀ y, y ∉ closedCube 2 (αbar + 1) → f y = 0) (hf_bd : ∀ y, |f y| ≤ B_m)
    (hf_hold : ∀ x z, |f x - f z| ≤ C_f * ‖x - z‖ ^ p)
    (hdeconv : ∀ (H : ℝ → ℂ) (M_H : ℝ), IntervalIntegrable H volume (-(K' : ℝ)) (K' : ℝ) →
      0 ≤ M_H → (∀ ξ ∈ Icc (-(K' : ℝ)) (K' : ℝ), ‖H ξ‖ ≤ M_H) →
      let h := (20 * (K' : ℝ))⁻¹; let δ := (4 * (K' : ℝ))⁻¹
      let η := log (K' : ℝ) / (4 * π ^ 2 * (K' : ℝ))
      let c : ℤ → ℝ := fun n ↦ (h / (2 * δ)) * (∫ ξ in (-(K' : ℝ))..(K' : ℝ),
        (H ξ / (sigmoidKernelHat η δ ξ : ℂ)) * eC (2 * π * I * ξ * (n * h))).re
      (∀ n : ℤ, |c n| ≤ C_coef1 * M_H * (K' : ℝ) ^ ((3 : ℝ) / 2)) ∧
      (∀ t : ℝ, |t| ≤ 2 * αbar → |(∫ ξ in (-(K' : ℝ))..(K' : ℝ), H ξ * eC (2 * π * I * ξ * t)).re -
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          c n * (sigmoid ((t - n * h + δ) / η) - sigmoid ((t - n * h - δ) / η))| ≤
        C_err1 * M_H / (K' : ℝ) ^ 4)) :
    let M_1 : ℝ := (2 * αbar + 2) ^ 2 * B_m; let I_psi2 : ℝ := ∫ u : E2, ‖u‖ ^ p * |psi2 u|
    ∃ wSub : Fin (K ^ 2) → WeightVec 2 1 r,
      (∀ s i j, |wSub s (.inputW i j)| ≤ αbar * (K : ℝ) * log (K : ℝ)) ∧
      (∀ s i, |wSub s (.inputB i)| ≤ αbar * (K : ℝ) * log (K : ℝ)) ∧
      (∀ s k, |wSub s (.outputW k)| ≤ (2 * π * C_coef1 * M_1 + 1) * (K : ℝ) ^ 2) ∧
      ∀ x ∈ halfOpenCube 2 αbar, |m x - ∑ s : Fin (K ^ 2), evalNet (wSub s) x| ≤
        (C_f * I_psi2 + 192 * π * M_1 + 2 * π * C_err1 * M_1 + 1) / (K' : ℝ) ^ p := by
  intro M_1 I_psi2
  have hk'_ge2 : (2 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'
  have hk'_pos : (0 : ℝ) < (K' : ℝ) := by linarith
  have hk'_le_k : (K' : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK'K
  have hM1_0 : 0 ≤ M_1 := by positivity
  let L_b : ℝ := (2 * αbar + 4) * (4 * π ^ 2) + 1
  have hlog_pos : 0 < log (K' : ℝ) := lt_of_lt_of_le (by nlinarith [sq_nonneg π]) hlog_lb
  have hlog_le : log (K' : ℝ) ≤ log (K : ℝ) := Real.log_le_log hk'_pos hk'_le_k
  let h := (20 * (K' : ℝ))⁻¹; let δ := (4 * (K' : ℝ))⁻¹
  let η := log (K' : ℝ) / (4 * π ^ 2 * (K' : ℝ)); have hη_pos : 0 < η := by positivity
  let θ : Fin M → ℝ := fun j ↦ 2 * π * (j : ℝ) / (M : ℝ)
  let c : Fin M → ℤ → ℝ := fun j n ↦ (h / (2 * δ)) * (∫ ξ in (-(K' : ℝ))..(K' : ℝ),
    (angProfile αbar (K' : ℝ) (θ j) f ξ / (sigmoidKernelHat η δ ξ : ℂ)) *
      eC (2 * π * I * ξ * ((n : ℝ) * h))).re
  have hc_prop : ∀ j : Fin M, (∀ n : ℤ, |c j n| ≤ C_coef1 * (M_1 * (K' : ℝ)) *
      (K' : ℝ) ^ ((3 : ℝ) / 2)) ∧ (∀ t : ℝ, |t| ≤ 2 * αbar → |(∫ ξ in (-(K' : ℝ))..(K' : ℝ),
        angProfile αbar (K' : ℝ) (θ j) f ξ * eC (2 * π * I * ξ * t)).re -
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c j n * (sigmoid ((t - (n : ℝ) * h + δ) / η) -
        sigmoid ((t - (n : ℝ) * h - δ) / η))| ≤ C_err1 * (M_1 * (K' : ℝ)) / (K' : ℝ) ^ 4) :=
    fun j ↦ let hcb := angProfile_cont_and_bound hα hBm0 hk'_pos hf_cont hf_bd (θ j)
      hdeconv (angProfile αbar (K' : ℝ) (θ j) f) (M_1 * (K' : ℝ))
        (hcb.1.intervalIntegrable _ _) (by positivity) hcb.2
  have hinv_η_le : L_b * (4 * π ^ 2)⁻¹ * η⁻¹ ≤ αbar * (K : ℝ) * log (K : ℝ) := by
    have h1 : L_b ≤ (log (K' : ℝ)) ^ 2 := by
      nlinarith [show 1 ≤ L_b by dsimp only [L_b]; nlinarith [sq_nonneg π]]
    have h2 : L_b * (K' : ℝ) / log (K' : ℝ) ≤ (K' : ℝ) * log (K : ℝ) := by
      rw [div_le_iff₀ hlog_pos]
      calc L_b * (K' : ℝ) ≤ (log (K' : ℝ)) ^ 2 * (K' : ℝ) := by gcongr
        _ = (K' : ℝ) * log (K' : ℝ) * log (K' : ℝ) := by ring
        _ ≤ (K' : ℝ) * log (K : ℝ) * log (K' : ℝ) := by gcongr
    rw [show L_b * (4 * π ^ 2)⁻¹ * η⁻¹ = L_b * (K' : ℝ) / log (K' : ℝ) by
      dsimp only [η]; field_simp [Real.pi_pos.ne', hk'_pos.ne', hlog_pos.ne']]
    have hlogK : 0 ≤ log (K : ℝ) := by linarith
    calc L_b * (K' : ℝ) / log (K' : ℝ) ≤ (K' : ℝ) * log (K : ℝ) := h2
      _ ≤ (K : ℝ) * log (K : ℝ) := by gcongr
      _ ≤ αbar * ((K : ℝ) * log (K : ℝ)) := le_mul_of_one_le_left (by positivity) hα
      _ = αbar * (K : ℝ) * log (K : ℝ) := by ring
  have h1_inv_η : η⁻¹ ≤ αbar * (K : ℝ) * log (K : ℝ) := by
    have h4pi : 1 ≤ L_b * (4 * π ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity)]; dsimp only [L_b]; nlinarith [sq_nonneg π]
    exact (by nlinarith [inv_pos.mpr hη_pos] : η⁻¹ ≤ L_b * (4 * π ^ 2)⁻¹ * η⁻¹).trans hinv_η_le
  have hbias : ∀ (kn : Fin (2 * N + 1)) (b : Bool),
      |(-(((kn : ℤ) - (N : ℤ) : ℤ) : ℝ) * h + if b then δ else -δ) / η| ≤
        αbar * (K : ℝ) * log (K : ℝ) := fun kn b ↦ by
    set n : ℤ := (kn : ℤ) - (N : ℤ)
    have hn_le : |(n : ℝ)| ≤ 20 * (2 * αbar + 2) * (K' : ℝ) + 1 :=
      (abs_le.mpr ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩ :
        |(n : ℝ)| ≤ (N : ℝ)).trans (by rw [hN_eq]; exact (Nat.ceil_lt_add_one (by positivity)).le)
    have hnh : |(n : ℝ) * h| ≤ 2 * αbar + 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < h)]
      calc |(n : ℝ)| * h ≤ (20 * (2 * αbar + 2) * (K' : ℝ) + 1) * (20 * (K' : ℝ))⁻¹ := by gcongr
        _ = (2 * αbar + 2) + (20 * (K' : ℝ))⁻¹ := by field_simp [hk'_pos.ne']
        _ ≤ 2 * αbar + 3 := by
          linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ 20 * (K' : ℝ))]
    have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ 4 * (K' : ℝ))
    have hbd : |if b then δ else -δ| = δ := by cases b <;> simp [abs_of_pos (by positivity : 0 < δ)]
    have hnum : |-(n : ℝ) * h + if b then δ else -δ| ≤ 2 * αbar + 4 := by
      have htri := abs_add_le (-(n : ℝ) * h) (if b then δ else -δ)
      rw [neg_mul, abs_neg, hbd] at htri; rw [neg_mul]; linarith
    rw [abs_div, abs_of_pos hη_pos, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (hnum.trans (by
      rw [le_mul_inv_iff₀ (by positivity)]; dsimp only [L_b]; linarith))
      (inv_nonneg.mpr hη_pos.le)).trans hinv_η_le
  have hout : ∀ (j : Fin M) (n : ℤ), |(2 * π / (M : ℝ)) * c j n| ≤
      (2 * π * C_coef1 * M_1 + 1) * (K : ℝ) ^ 2 := fun j n ↦ by
    have hK'leM : (K' : ℝ) ≤ (M : ℝ) := by exact_mod_cast hKM
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π / (M : ℝ))]
    have hpow : (K' : ℝ) ^ ((3 : ℝ) / 2) ≤ (K : ℝ) ^ 2 := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (K' : ℝ))
        (by norm_num : ((3 : ℝ) / 2) ≤ 2)
      rw [Real.rpow_two] at h1; exact h1.trans (pow_le_pow_left₀ hk'_pos.le hk'_le_k 2)
    calc (2 * π / (M : ℝ)) * |c j n|
        ≤ (2 * π / (K' : ℝ)) * (C_coef1 * (M_1 * (K' : ℝ)) * (K' : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) hk'_pos hK'leM)
            ((hc_prop j).1 n) (abs_nonneg _) (by positivity)
      _ = 2 * π * C_coef1 * M_1 * (K' : ℝ) ^ ((3 : ℝ) / 2) := by field_simp [hk'_pos.ne']
      _ ≤ (2 * π * C_coef1 * M_1 + 1) * (K : ℝ) ^ 2 := by
          nlinarith [show 0 ≤ (K : ℝ) ^ 2 by positivity,
            mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * π * C_coef1 * M_1)]
  obtain ⟨wSub, hW, hB, hO, hEval⟩ := pack_sigmoid_subnetworks (r := r) hr hcard hη_pos
    ((inv_nonneg.mpr hη_pos.le).trans h1_inv_η) ((inv_nonneg.mpr hη_pos.le).trans h1_inv_η)
    (by positivity) h1_inv_η θ c hbias hout
  refine ⟨wSub, hW, hB, hO, fun x hx ↦ ?_⟩
  have hx_cl : x ∈ closedCube 2 αbar := halfOpenCube_subset_closedCube 2 αbar hx
  let gK : ℝ := ∫ y : E2, f y * ((K' : ℝ) ^ 2 * psi2 ((K' : ℝ) • (x - y)))
  let S_ang : ℝ := (2 * π / (M : ℝ)) * ∑ j : Fin M,
    (∫ ξ in (-(K' : ℝ))..(K' : ℝ), angProfile αbar (K' : ℝ) (θ j) f ξ * eDir ξ (θ j) x).re
  have herr1 : |m x - gK| ≤ (C_f * I_psi2) / (K' : ℝ) ^ p := by
    rw [← hf_eq x hx_cl]; exact conv2D_approx_bound hp0 hp1 hk'_pos hf_cont hf_bd hf_hold x
  have herr2 : |gK - S_ang| ≤ (192 * π * M_1) / (K' : ℝ) ^ p := by
    have h1 := conv2D_angular_fubini_err hα hBm0 hk'_pos hM_ge1 hM_lb hf_cont hf_supp hf_bd hx_cl
    have h2 := half_pow_le_div_cube (by omega : 1 ≤ K') hKM
    have hkp : (K' : ℝ) ^ p ≤ (K' : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
    have h3 : (K' : ℝ) ^ 2 * (1 / 2 : ℝ) ^ M ≤ 48 / (K' : ℝ) ^ p := by
      calc (K' : ℝ) ^ 2 * (1 / 2 : ℝ) ^ M ≤ (K' : ℝ) ^ 2 * (48 / (K' : ℝ) ^ 3) := by gcongr
        _ = 48 / (K' : ℝ) := by field_simp [hk'_pos.ne']
        _ ≤ 48 / (K' : ℝ) ^ p :=
            div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hk'_pos _) hkp
    calc |gK - S_ang| ≤ 4 * π * M_1 * ((K' : ℝ) ^ 2 * (1 / 2 : ℝ) ^ M) := by
            dsimp only [gK, S_ang, M_1]; linarith
      _ ≤ 4 * π * M_1 * (48 / (K' : ℝ) ^ p) := by gcongr
      _ = (192 * π * M_1) / (K' : ℝ) ^ p := by ring
  have herr3 : |S_ang - ∑ s : Fin (K ^ 2), evalNet (wSub s) x| ≤
      (2 * π * C_err1 * M_1) / (K' : ℝ) ^ p := by
    rw [hEval x]; dsimp only [S_ang]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * π / (M : ℝ))]
    have hterm : ∀ j : Fin M, |(∫ ξ in (-(K' : ℝ))..(K' : ℝ), angProfile αbar (K' : ℝ) (θ j) f ξ *
          eDir ξ (θ j) x).re - ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          c j n * (sigmoid ((dirDot (θ j) x - (n : ℝ) * h + δ) / η) -
            sigmoid ((dirDot (θ j) x - (n : ℝ) * h - δ) / η))| ≤
        C_err1 * (M_1 * (K' : ℝ)) / (K' : ℝ) ^ 4 := fun j ↦
      (hc_prop j).2 (dirDot (θ j) x) (by
        have h0 := mem_closedCube_iff_abs_le.mp hx_cl 0
        have h1 := mem_closedCube_iff_abs_le.mp hx_cl 1
        calc |dirDot (θ j) x| ≤ |cos (θ j) * x 0| + |sin (θ j) * x 1| := abs_add_le _ _
          _ = |cos (θ j)| * |x 0| + |sin (θ j)| * |x 1| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * αbar + 1 * αbar := by
            gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
          _ = 2 * αbar := by ring)
    have hsum_le : |∑ j : Fin M, _| ≤ (M : ℝ) * (C_err1 * (M_1 * (K' : ℝ)) / (K' : ℝ) ^ 4) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp))
    have hkp3 : (K' : ℝ) ^ p ≤ (K' : ℝ) ^ 3 := by
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le
        (by linarith : (1 : ℝ) ≤ (K' : ℝ)) (by linarith : p ≤ 3)
    calc (2 * π / (M : ℝ)) * |∑ j : Fin M, _|
        ≤ (2 * π / (M : ℝ)) * ((M : ℝ) * (C_err1 * (M_1 * (K' : ℝ)) / (K' : ℝ) ^ 4)) := by gcongr
      _ = (2 * π * C_err1 * M_1) / (K' : ℝ) ^ 3 := by
          field_simp [hk'_pos.ne', (Nat.cast_ne_zero.mpr (by omega) : (M : ℝ) ≠ 0)]
      _ ≤ (2 * π * C_err1 * M_1) / (K' : ℝ) ^ p :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hk'_pos _) hkp3
  have h1 : |m x - ∑ s : Fin (K ^ 2), evalNet (wSub s) x| ≤
      |m x - gK| + |gK - S_ang| + |S_ang - ∑ s : Fin (K ^ 2), evalNet (wSub s) x| := by
    linarith [abs_sub_le (m x) gK (∑ s : Fin (K ^ 2), evalNet (wSub s) x),
      abs_sub_le gK S_ang (∑ s : Fin (K ^ 2), evalNet (wSub s) x)]
  have hpos : 0 ≤ (1 : ℝ) / (K' : ℝ) ^ p := by positivity
  linarith [add_div (C_f * I_psi2) (192 * π * M_1) ((K' : ℝ) ^ p),
    add_div (C_f * I_psi2 + 192 * π * M_1) (2 * π * C_err1 * M_1) ((K' : ℝ) ^ p),
    add_div (C_f * I_psi2 + 192 * π * M_1 + 2 * π * C_err1 * M_1) 1 ((K' : ℝ) ^ p)]

/-- Two-dimensional shallow (`L = 1`, `d = 2`, `0 < p ≤ 1`) boundary case of Lemma 1: any `(p,
C)`-smooth function on `ℝ²` can be approximated on `[-αbar, αbar)²` at
rate `O(K^{-p})` by a sum of `K²` width-`r`, depth-`1` logistic-sigmoid subnetworks with input
weights/biases bounded by `αbar * K * log K` and output weights bounded by `c_out * K²`. -/
theorem le1_shallow_dim2 {r : ℕ} {p C αbar : ℝ} (hr : 1 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hC : 0 < C) (hα : 1 ≤ αbar) {m : EuclideanSpace ℝ (Fin 2) → ℝ} (hm : IsPSmooth p C m) :
    ∃ (c_out c_err : ℝ) (K₀ : ℕ), 0 < c_out ∧ 0 < c_err ∧ 2 ≤ K₀ ∧
      ∀ K : ℕ, K₀ ≤ K →
        ∃ wSub : Fin (K ^ 2) → WeightVec 2 1 r,
          (∀ s i j, |wSub s (.inputW i j)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
          (∀ s i, |wSub s (.inputB i)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
          (∀ s k, |wSub s (.outputW k)| ≤ c_out * (K : ℝ) ^ 2) ∧
          ∀ x ∈ halfOpenCube 2 αbar,
            |m x - ∑ s : Fin (K ^ 2), evalNet (wSub s) x| ≤ c_err / (K : ℝ) ^ p := by
  obtain ⟨f, B_m, C_f, hBm0, hCf0, hf_cont, hf_eq, hf_supp, hf_bd, hf_hold⟩ :=
    exists_compact_holder_ext hp0 hp1 hC hm
  obtain ⟨C_err1, C_coef1, K_dec, hCerr1, hCcoef1, hKdec, hdeconv⟩ :=
    deconv_sigmoid_approx_1D (R := 2 * αbar) (by linarith)
  let M_1 : ℝ := (2 * αbar + 2) ^ 2 * B_m; let I_psi2 : ℝ := ∫ u : E2, ‖u‖ ^ p * |psi2 u|
  have hI_psi2 : 0 ≤ I_psi2 := integral_nonneg fun u ↦ by positivity
  let C_pack : ℕ := max (Nat.ceil (4 * exp 1 * (2 * π * (3 * αbar + 2))) + 1)
    (4 * Nat.ceil (20 * (2 * αbar + 2)) + 2)
  have hCpack_pos : 2 ≤ C_pack := le_trans (by omega) (le_max_right _ _)
  let L_b : ℝ := (2 * αbar + 4) * (4 * π ^ 2) + 1
  let K₀ : ℕ := C_pack * max K_dec (Nat.ceil (exp L_b) + 1)
  let c_out : ℝ := 2 * π * C_coef1 * M_1 + 1
  let c_err : ℝ := (2 * (C_pack : ℝ)) ^ p *
    (C_f * I_psi2 + 192 * π * M_1 + 2 * π * C_err1 * M_1 + 1)
  refine ⟨c_out, c_err, K₀, by positivity, by positivity,
    le_trans (by omega) (Nat.mul_le_mul hCpack_pos (le_trans hKdec (le_max_left _ _))),
    fun K hK ↦ ?_⟩
  let K' : ℕ := K / C_pack
  have hK'_ge_max : max K_dec (Nat.ceil (exp L_b) + 1) ≤ K' := by
    dsimp only [K']; rw [Nat.le_div_iff_mul_le (by omega : 0 < C_pack), mul_comm]; exact hK
  have hK'_dec : K_dec ≤ K' := le_trans (le_max_left _ _) hK'_ge_max
  have hK'_exp : Nat.ceil (exp L_b) + 1 ≤ K' := le_trans (le_max_right _ _) hK'_ge_max
  have hK'_ge2 : 2 ≤ K' := le_trans hKdec hK'_dec
  have hk'_pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr (by omega)
  let M : ℕ := Nat.ceil (4 * exp 1 * (2 * π * (3 * αbar + 2) * (K' : ℝ))) + 1
  let N : ℕ := Nat.ceil (20 * (2 * αbar + 2) * (K' : ℝ))
  have hM_lb : 4 * exp 1 * (2 * π * (3 * αbar + 2) * (K' : ℝ)) ≤ (M : ℝ) := by
    dsimp only [M]; push_cast
    linarith [Nat.le_ceil (4 * exp 1 * (2 * π * (3 * αbar + 2) * (K' : ℝ)))]
  have hKM : K' ≤ M := by
    have h1 : (1 : ℝ) ≤ 4 * exp 1 * (2 * π * (3 * αbar + 2)) := by
      have h2 : (1 : ℝ) ≤ 2 * π * (3 * αbar + 2) := by nlinarith [Real.pi_gt_three]
      have h3 : (1 : ℝ) ≤ 4 * exp 1 := by linarith [show (1 : ℝ) ≤ exp 1 by simp]
      nlinarith
    exact_mod_cast (calc (K' : ℝ) = 1 * (K' : ℝ) := (one_mul _).symm
      _ ≤ 4 * exp 1 * (2 * π * (3 * αbar + 2)) * (K' : ℝ) := by gcongr
      _ = 4 * exp 1 * (2 * π * (3 * αbar + 2) * (K' : ℝ)) := by ring
      _ ≤ (M : ℝ) := hM_lb)
  have hcard : M * (2 * (2 * N + 1)) ≤ K ^ 2 := by
    have hM_le : M ≤ C_pack * K' := by
      have h1 : Nat.ceil (4 * exp 1 * (2 * π * (3 * αbar + 2) * (K' : ℝ))) ≤
          Nat.ceil (4 * exp 1 * (2 * π * (3 * αbar + 2))) * K' := by
        rw [Nat.ceil_le]; push_cast
        calc 4 * exp 1 * (2 * π * (3 * αbar + 2) * (K' : ℝ))
            = 4 * exp 1 * (2 * π * (3 * αbar + 2)) * (K' : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hk'_pos.le
      calc M ≤ Nat.ceil (4 * exp 1 * (2 * π * (3 * αbar + 2))) * K' + K' := by omega
        _ = (Nat.ceil (4 * exp 1 * (2 * π * (3 * αbar + 2))) + 1) * K' := by ring
        _ ≤ C_pack * K' := Nat.mul_le_mul_right K' (le_max_left _ _)
    have h2N_le : 2 * (2 * N + 1) ≤ C_pack * K' := by
      have h1 : N ≤ Nat.ceil (20 * (2 * αbar + 2)) * K' := by
        rw [Nat.ceil_le]; push_cast; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hk'_pos.le
      calc 2 * (2 * N + 1) ≤ 4 * (Nat.ceil (20 * (2 * αbar + 2)) * K') + 2 * K' := by omega
        _ = (4 * Nat.ceil (20 * (2 * αbar + 2)) + 2) * K' := by ring
        _ ≤ C_pack * K' := Nat.mul_le_mul_right K' (le_max_right _ _)
    calc M * (2 * (2 * N + 1)) ≤ (C_pack * K') * (C_pack * K') := Nat.mul_le_mul hM_le h2N_le
      _ ≤ K * K := Nat.mul_le_mul (Nat.mul_div_le K C_pack) (Nat.mul_div_le K C_pack)
      _ = K ^ 2 := (sq K).symm
  have hlog_lb : L_b ≤ log (K' : ℝ) := by
    have h1 : exp L_b ≤ (K' : ℝ) := by
      have h2 : (Nat.ceil (exp L_b) : ℝ) ≤ (K' : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (exp L_b) ≤ K')
      linarith [Nat.le_ceil (exp L_b)]
    exact (Real.log_exp L_b).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
  obtain ⟨wSub, hW, hB, hO, hErr⟩ := le1_shallow_dim2_step hr hp0 hp1 hα hBm0 hCerr1
    hCcoef1 hK'_ge2 (Nat.div_le_self K C_pack) (by omega) hKM hcard hM_lb rfl hlog_lb hf_cont hf_eq
    hf_supp hf_bd hf_hold (hdeconv K' hK'_dec)
  refine ⟨wSub, hW, hB, hO, fun x hx ↦ ?_⟩
  have hK_pos : 0 < K := lt_of_lt_of_le (by omega : 0 < K') (Nat.div_le_self K C_pack)
  have hk_le_pack : (K : ℝ) ≤ 2 * (C_pack : ℝ) * (K' : ℝ) := by
    have h1 : K < C_pack * (K' + 1) := by
      have := Nat.lt_div_mul_add (a := K) (by omega : 0 < C_pack); dsimp only [K']; linarith
    exact_mod_cast (by nlinarith [show K' + 1 ≤ 2 * K' by omega] : K ≤ 2 * C_pack * K')
  have hrpow_K : (K : ℝ) ^ p ≤ (2 * (C_pack : ℝ)) ^ p * (K' : ℝ) ^ p :=
    (Real.rpow_le_rpow (Nat.cast_nonneg K) hk_le_pack hp0.le).trans_eq
      (Real.mul_rpow (by positivity) hk'_pos.le)
  calc |m x - ∑ s : Fin (K ^ 2), evalNet (wSub s) x|
      ≤ (C_f * I_psi2 + 192 * π * M_1 + 2 * π * C_err1 * M_1 + 1) / (K' : ℝ) ^ p := hErr x hx
    _ = c_err / ((2 * (C_pack : ℝ)) ^ p * (K' : ℝ) ^ p) := by
        dsimp only [c_err]
        field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * (C_pack : ℝ)) p).ne']
    _ ≤ c_err / (K : ℝ) ^ p :=
        div_le_div_of_nonneg_left (by positivity)
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hK_pos) p) hrpow_K

/-- Combined `L = 1`, `smoothOrder p + d = 2` shallow boundary case (`d = 1, 1 < p ≤ 2` or
`d = 2, 0 < p ≤ 1`) of Lemma 1. -/
theorem le1_shallow_boundary {d L r : ℕ} {p C αbar : ℝ} (hd : 1 ≤ d) (hp : 0 < p)
    (hC : 0 < C) (hα : 1 ≤ αbar) (hL : 1 ≤ L) (hL_clog : Nat.clog 2 (smoothOrder p + d) ≤ L)
    (hnot : ¬ (2 ≤ smoothOrder p + d → 2 ≤ L))
    (hr : 4 * (p + (d : ℝ)) * ((smoothOrder p + d : ℕ) : ℝ) ≤ (r : ℝ))
    {B_n : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : IsPSmooth p C m) :
    ∃ (c_out c_err : ℝ) (K₀ : ℕ), 0 < c_out ∧ 0 < c_err ∧ 2 ≤ K₀ ∧
      ∀ K : ℕ, K₀ ≤ K →
        ∃ wSub : Fin (K ^ d) → WeightVec d L r,
          (∀ s i j, |wSub s (.inputW i j)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
          (∀ s i, |wSub s (.inputB i)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
          (∀ s l i k, |wSub s (.hiddenW l i k)| ≤ B_n) ∧
          (∀ s l i, |wSub s (.hiddenB l i)| ≤ B_n) ∧
          (∀ s k, |wSub s (.outputW k)| ≤ c_out * (K : ℝ) ^ (smoothOrder p + d)) ∧
          (∀ (s : Fin (K ^ d)) (l : Fin (L - 1)) (i : Fin r), l.val = 0 →
            ∃ S : Finset (Fin r), S.card ≤ 8 * max 2 (smoothOrder p + d) ∧
              ∀ k : Fin r, k ∉ S → wSub s (.hiddenW l i k) = 0) ∧
          ∀ x ∈ halfOpenCube d αbar,
            |m x - ∑ s : Fin (K ^ d), evalNet (wSub s) x| ≤ c_err / (K : ℝ) ^ p := by
  push Not at hnot
  have hL1 : L = 1 := by omega
  have hqd_le : smoothOrder p + d ≤ 2 :=
    ((Nat.clog_le_iff_le_pow one_lt_two).mp (by omega : Nat.clog 2 (smoothOrder p + d) ≤
      1)).trans_eq
      (pow_one 2)
  have hqd : smoothOrder p + d = 2 := by omega
  have hr1 : 1 ≤ r := by
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hqdR : (1 : ℝ) ≤ ((smoothOrder p + d : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ smoothOrder p + d)
    exact_mod_cast (by nlinarith : (1 : ℝ) ≤ (r : ℝ))
  have hadd := smoothOrder_add_smoothFrac p
  have hfp := smoothFrac_pos hp
  have hfl := smoothFrac_le_one hp
  subst hL1
  rcases (by omega : (d = 1 ∧ smoothOrder p = 1) ∨ (d = 2 ∧ smoothOrder p = 0)) with
    ⟨rfl, hq1⟩ | ⟨rfl, hq0⟩
  · have hp1 : 1 < p := by rw [hq1, Nat.cast_one] at hadd; linarith
    have hp2 : p ≤ 2 := by rw [hq1, Nat.cast_one] at hadd; linarith
    obtain ⟨c_out, c_err, K₀, hc_out, hc_err, hK₀, hK⟩ :=
      le1_shallow_dim1 hr1 hp1 hp2 hC hα hm
    exact ⟨c_out, c_err, K₀, hc_out, hc_err, hK₀, fun K hKle ↦
      let ⟨w, h1, h2, h3, h4⟩ := hK K hKle
      ⟨w, h1, h2, fun _ l _ _ ↦ l.elim0, fun _ l _ ↦ l.elim0, by simpa [hqd] using h3,
        fun _ l _ _ ↦ l.elim0, h4⟩⟩
  · have hp1 : p ≤ 1 := by rw [hq0, Nat.cast_zero, zero_add] at hadd; linarith
    obtain ⟨c_out, c_err, K₀, hc_out, hc_err, hK₀, hK⟩ :=
      le1_shallow_dim2 hr1 hp hp1 hC hα hm
    exact ⟨c_out, c_err, K₀, hc_out, hc_err, hK₀, fun K hKle ↦
      let ⟨w, h1, h2, h3, h4⟩ := hK K hKle
      ⟨w, h1, h2, fun _ l _ _ ↦ l.elim0, fun _ l _ ↦ l.elim0, by simpa [hqd] using h3,
        fun _ l _ _ ↦ l.elim0, h4⟩⟩

end Papers.arxiv_2608_25743
