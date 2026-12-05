module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Sain, Siddharth Dwivedi,
   "Large-party limit of topological entanglement entropy in Chern-Simons theory",
   arXiv:2601.00406 (v1), https://arxiv.org/abs/2601.00406, DOI:
   https://doi.org/10.1007/JHEP05(2026)295. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FresnelTransition
public import Papers.arxiv_2601_00406.PoissonSummation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Quadratic Stationary Phase Asymptotics (Appendix B)

This module formalizes exact quadratic stationary-phase asymptotics (`K^{-1/2}` leading order,
quantitative `O(K⁻¹)` error bounds, and `K^{-3/2}` vanishing-boundary asymptotics) for Case 1
(`x₀ = a < b`), Case 3 (`x₀ = b > a`), and Case 2 (`a < x₀ < b`) from Appendix B of
Sain–Dwivedi (arXiv:2601.00406) under standard Lean axioms, together with shared Taylor,
reflection, and Fresnel comparison helpers used by `StationaryPhase`.
-/

public section

noncomputable section

open Complex Filter intervalIntegral MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2601_00406

/-! ### Shared Taylor, Reflection, and Fresnel Integral Helpers -/

/-- Interval integrability of a product of continuous functions on `[a, b]`. -/
lemma intervalIntegrable_Icc_mul {a b : ℝ} (hab : a ≤ b) {f E : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hE : ContinuousOn E (Icc a b)) :
    IntervalIntegrable (fun x ↦ f x * E x) volume a b :=
  intervalIntegrable_Icc hab (hf.mul hE)

private lemma intervalIntegrable_Icc_sub_mul {a b : ℝ} (hab : a ≤ b) {f E : ℝ → ℂ} (c : ℂ)
    (hf : ContinuousOn f (Icc a b)) (hE : ContinuousOn E (Icc a b)) :
    IntervalIntegrable (fun x ↦ (f x - c) * E x) volume a b :=
  intervalIntegrable_Icc hab ((hf.sub (continuousOn_const (c := c))).mul hE)

/-- Restriction of `derivWithin` to a subinterval `[c, d] ⊆ [a, b]` (`c < d`) agrees with
`derivWithin` on `[a, b]`. -/
lemma derivWithin_mono_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hcd : c < d) (hsub : Icc c d ⊆ Icc a b) {g : ℝ → E}
    (hg : DifferentiableOn ℝ g (Icc a b)) {x : ℝ} (hx : x ∈ Icc c d) :
    derivWithin g (Icc c d) x = derivWithin g (Icc a b) x :=
  ((hg x (hsub hx)).hasDerivWithinAt.mono hsub).derivWithin (uniqueDiffOn_Icc hcd x hx)

/-- Mean-value Lipschitz bound `‖g x - g a‖ ≤ C * (x - a)` on `[a, b]`. -/
lemma norm_sub_le_of_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b C : ℝ} {g g' : ℝ → E} (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hbd : ∀ x ∈ Icc a b, ‖g' x‖ ≤ C) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖g x - g a‖ ≤ C * (x - a) := by
  simpa [Real.norm_of_nonneg (sub_nonneg.mpr hx.1)] using
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := g') (C := C) hg hbd (left_mem_Icc.mpr (hx.1.trans hx.2)) hx

/-- Exact antiderivative evaluation `∫ t in a..x, C * (t - a)^k = C/(k+1) * (x - a)^(k+1)`. -/
lemma integral_const_mul_sub_pow (a x C : ℝ) (k : ℕ) :
    ∫ t in a..x, C * (t - a) ^ k = C / (k + 1 : ℝ) * (x - a) ^ (k + 1) := by
  have hd : ∀ t ∈ uIcc a x, HasDerivAt (fun s : ℝ ↦ C / (k + 1 : ℝ) * (s - a) ^ (k + 1))
      (C * (t - a) ^ k) t := fun t _ ↦
    ((((hasDerivAt_id t).sub_const a).pow (k + 1)).const_mul (C / (k + 1 : ℝ))).congr_deriv (by
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      simp only [id_eq, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one]; field_simp [hk])
  rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable a x)]
  simp

/-- Power-bound integration on `[a, b]`: `‖g' x‖ ≤ C * (x - a)^k` implies
`‖g x - g a‖ ≤ C/(k+1) * (x - a)^(k+1)`. -/
lemma norm_sub_le_of_deriv_le_mul_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b C : ℝ} {k : ℕ} (_ : 0 ≤ C) {g g' : ℝ → E}
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x) (hg' : ContinuousOn g' (Icc a b))
    (hbd : ∀ x ∈ Icc a b, ‖g' x‖ ≤ C * (x - a) ^ k) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖g x - g a‖ ≤ C / (k + 1 : ℝ) * (x - a) ^ (k + 1) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax; · simp
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
  have hftc : ∫ t in a..x, g' t = g x - g a := integral_eq_sub_of_hasDerivAt_of_le hx.1
    (fun t ht ↦ ((hg t (hsub ht)).continuousWithinAt).mono hsub)
    (fun t ht ↦ (hg t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))) (intervalIntegrable_Icc hx.1 (hg'.mono hsub))
  rw [← hftc, ← integral_const_mul_sub_pow a x C k]
  exact norm_integral_le_of_norm_le hx.1
    (Filter.Eventually.of_forall fun t ht ↦ hbd t (hsub ⟨ht.1.le, ht.2⟩))
    ((by fun_prop : Continuous _).intervalIntegrable a x)

private lemma norm_integral_sub_head_le {a b d M : ℝ} (had : a ≤ d) (hdb : d ≤ b) (hM : 0 ≤ M)
    {g : ℝ → ℂ} {E : ℝ → ℂ} (hg : ∀ x ∈ Icc a b, ‖g x - g a‖ ≤ M * (x - a))
    (hE : ∀ x : ℝ, ‖E x‖ = 1) : ‖∫ x in a..d, (g x - g a) * E x‖ ≤ M * (d - a) ^ 2 := by
  have hconst : ‖∫ x in a..d, (g x - g a) * E x‖ ≤ (M * (d - a)) * |d - a| :=
    norm_integral_le_of_norm_le_const fun x hx ↦ by
      rw [uIoc_of_le had] at hx; rw [norm_mul, hE x, mul_one]
      exact (hg x ⟨hx.1.le, hx.2.trans hdb⟩).trans
        (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hM)
  rw [abs_of_nonneg (sub_nonneg.mpr had)] at hconst; exact hconst.trans_eq (by ring)

/-- Lipschitz bound `‖exp(i u) - exp(i v)‖ ≤ |u - v|` for real phases. -/
lemma norm_exp_I_sub_exp_I_le (u v : ℝ) :
    ‖cexp (I * (u : ℂ)) - cexp (I * (v : ℂ))‖ ≤ |u - v| := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ cexp (I * (s : ℂ))) (I * cexp (I * (t : ℂ))) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).ofReal_comp).const_mul I).cexp
  simpa [Real.norm_eq_abs] using
    (convex_Icc (min u v) (max u v)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ cexp (I * (t : ℂ))) (f' := fun t : ℝ ↦ I * cexp (I * (t : ℂ)))
      (C := 1) (fun t _ ↦ (hd t).hasDerivWithinAt)
      (fun t _ ↦ by rw [norm_mul, Complex.norm_I, one_mul, norm_cexp_I_mul])
      ⟨min_le_right u v, le_max_right u v⟩ ⟨min_le_left u v, le_max_left u v⟩

private lemma integral_exp_I_sq_zero (A : ℝ) :
    ∫ y in (0 : ℝ)..A, cexp (I * (y : ℂ) ^ 2) =
      ((Real.fresnelCosTail 0 : ℂ) + I * (Real.fresnelSinTail 0 : ℂ)) -
      ((Real.fresnelCosTail A : ℂ) + I * (Real.fresnelSinTail A : ℂ)) := by
  have hpt (y : ℝ) : cexp (I * (y : ℂ) ^ 2) =
      ((Real.cos (y ^ 2) : ℝ) : ℂ) + I * ((Real.sin (y ^ 2) : ℝ) : ℂ) := by
    rw [show I * (y : ℂ) ^ 2 = ((y ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  simp_rw [hpt]
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) 0 A)
      (Continuous.intervalIntegrable (by fun_prop) 0 A), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    Real.intervalIntegral_cos_sq_eq, Real.intervalIntegral_sin_sq_eq, Real.fresnelCosTail_def,
    Real.fresnelCosTail_def, Real.fresnelSinTail_def, Real.fresnelSinTail_def]
  simp only [zero_mul, Real.fresnelC_zero, Real.fresnelS_zero]; push_cast; ring

/-- Fresnel quantitative error bound for the pure quadratic exponential integral on `[a, b]`. -/
lemma norm_integral_exp_I_quad_left_sub_le {a b φ₀ ω K : ℝ} (hab : a < b)
    (hω : 0 < ω) (hK : 0 < K) :
    ‖(∫ x in a..b, cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))) -
        cexp (I * (K : ℂ) * (φ₀ : ℂ)) *
          ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) * cexp (I * Real.pi / 4))‖ ≤
      1 / (K * ω * (b - a)) + 2 / (K ^ 2 * ω ^ 2 * (b - a) ^ 3) := by
  have hfactor : (∫ x in a..b, cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))) =
      cexp (I * (K : ℂ) * (φ₀ : ℂ)) *
        ∫ x in a..b, cexp (I * (K : ℂ) * ((ω / 2 * (x - a) ^ 2 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr fun x _ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring
  let c : ℝ := Real.sqrt (K * ω / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = K * ω / 2 := Real.sq_sqrt (by positivity)
  have hsub1 : ∫ x in a..b, cexp (I * (K : ℂ) * ((ω / 2 * (x - a) ^ 2 : ℝ) : ℂ)) =
      ∫ t in (0 : ℝ)..(b - a), cexp (I * (K : ℂ) * ((ω / 2 * t ^ 2 : ℝ) : ℂ)) := by
    convert (integral_comp_sub_right
      (fun t : ℝ ↦ cexp (I * (K : ℂ) * ((ω / 2 * t ^ 2 : ℝ) : ℂ))) a (a := a) (b := b)) using 2
    ring
  have hsub2 : ∫ t in (0 : ℝ)..(b - a), cexp (I * (K : ℂ) * ((ω / 2 * t ^ 2 : ℝ) : ℂ)) =
      (c⁻¹ : ℝ) • ∫ y in (0 : ℝ)..(c * (b - a)), cexp (I * (y : ℂ) ^ 2) := by
    have h := integral_comp_mul_left (fun y : ℝ ↦ cexp (I * (y : ℂ) ^ 2))
      hc_pos.ne' (a := 0) (b := b - a)
    simp only [mul_zero] at h; rw [← h]
    refine integral_congr fun t _ ↦ ?_; congr 1
    rw [← Complex.ofReal_pow (c * t) 2, mul_pow, hc_sq]; push_cast; ring
  have h0_eq : (Real.fresnelCosTail 0 : ℂ) + I * (Real.fresnelSinTail 0 : ℂ) =
      ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * cexp (I * Real.pi / 4) := by
    have hinv2 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      rw [inv_eq_one_div, div_eq_div_iff (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num)),
        one_mul, Real.mul_self_sqrt (by norm_num)]
    rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero,
      show I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Real.sqrt_div Real.pi_pos.le, hinv2]; push_cast; ring
  have hlead : (c⁻¹ : ℝ) • ((Real.fresnelCosTail 0 : ℂ) + I * (Real.fresnelSinTail 0 : ℂ)) =
      (1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) * cexp (I * Real.pi / 4) := by
    have hc_inv : c⁻¹ = Real.sqrt (2 / (K * ω)) := by
      rw [inv_eq_one_div, show c = Real.sqrt (K * ω) / Real.sqrt 2 from
        Real.sqrt_div (by positivity) _, one_div_div, ← Real.sqrt_div (by norm_num)]
    rw [h0_eq, hc_inv, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2; rw [show 2 * Real.pi / (K * ω) = 2 / (K * ω) * Real.pi by ring,
      Real.sqrt_mul (by positivity)]; push_cast; ring
  have htail_bd : ‖(Real.fresnelCosTail (c * (b - a)) : ℂ) +
        I * (Real.fresnelSinTail (c * (b - a)) : ℂ)‖ ≤
      1 / (2 * (c * (b - a))) + 1 / (2 * (c * (b - a)) ^ 3) := by
    let A := c * (b - a); have hA : 0 < A := mul_pos hc_pos (sub_pos.mpr hab)
    have htail := Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le hA
    have htri := norm_add_le
      (((Real.fresnelCosTail A : ℂ) + I * (Real.fresnelSinTail A : ℂ)) -
        (-cexp (I * (A : ℂ) ^ 2) / (2 * I * (A : ℂ))))
      (-cexp (I * (A : ℂ) ^ 2) / (2 * I * (A : ℂ)))
    rw [sub_add_cancel] at htri
    have hdiv : ‖-cexp (I * (A : ℂ) ^ 2) / (2 * I * (A : ℂ))‖ = 1 / (2 * A) := by
      rw [norm_div, norm_neg, show I * (A : ℂ) ^ 2 = ((A ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
        Complex.norm_I, mul_one, Complex.norm_of_nonneg hA.le]
    linarith
  rw [hfactor, hsub1, hsub2, integral_exp_I_sq_zero, smul_sub, hlead, ← mul_sub, norm_mul,
    norm_cexp_I_mul_mul, one_mul, sub_sub_cancel_left, norm_neg, Complex.real_smul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
  refine (mul_le_mul_of_nonneg_left htail_bd (inv_nonneg.mpr hc_pos.le)).trans_eq ?_
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  calc c⁻¹ * (1 / (2 * (c * (b - a))) + 1 / (2 * (c * (b - a)) ^ 3))
      = 1 / (2 * c ^ 2 * (b - a)) + 1 / (2 * (c ^ 2) ^ 2 * (b - a) ^ 3) := by
        field_simp [hc_pos.ne', hba]
    _ = 1 / (K * ω * (b - a)) + 2 / (K ^ 2 * ω ^ 2 * (b - a) ^ 3) := by
        rw [hc_sq]; field_simp [hK.ne', hω.ne', hba]

private lemma integral_mul_sub_quad_ibp {a d b φ₀ ω K : ℝ} (hdb : d ≤ b) (hω : 0 < ω)
    (hK : 0 < K) {u u' : ℝ → ℂ} (hu_cont : ContinuousOn u (Icc d b))
    (hu_d : ∀ x ∈ Ioo d b, HasDerivAt u (u' x) x) (hu'_cont : ContinuousOn u' (Icc d b)) :
    (∫ x in d..b, u x * ((x - a : ℝ) : ℂ) *
        cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))) =
      (I * (K : ℂ) * (ω : ℂ))⁻¹ *
          (u b * cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (b - a) ^ 2 : ℝ) : ℂ)) -
           u d * cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (d - a) ^ 2 : ℝ) : ℂ))) -
        (I * (K : ℂ) * (ω : ℂ))⁻¹ *
          ∫ x in d..b, u' x * cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ)) := by
  let E : ℝ → ℂ := fun x ↦ cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))
  let c : ℂ := I * (K : ℂ) * (ω : ℂ)
  have hc : c ≠ 0 := by simp [c, hK.ne', hω.ne']
  have hv_d : ∀ x ∈ Ioo (min d b) (max d b),
      HasDerivAt (fun t ↦ c⁻¹ * E t) (((x - a : ℝ) : ℂ) * E x) x := fun x _ ↦ by
    have hpoly : HasDerivAt (fun t : ℝ ↦ φ₀ + ω / 2 * (t - a) ^ 2) (ω * (x - a)) x :=
      ((((hasDerivAt_id x).sub_const a).pow 2).const_mul (ω / 2) |>.const_add
        φ₀).congr_deriv (by simp [id_eq]; ring)
    have harg : HasDerivAt (fun t : ℝ ↦ I * (K : ℂ) *
        ((φ₀ + ω / 2 * (t - a) ^ 2 : ℝ) : ℂ)) (c * ((x - a : ℝ) : ℂ)) x :=
      ((hpoly.ofReal_comp).const_mul (I * (K : ℂ))).congr_deriv
        (by simp only [c]; push_cast; ring)
    exact ((harg.cexp).const_mul c⁻¹).congr_deriv (by simp only [E]; field_simp [hc])
  have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by rwa [uIcc_of_le hdb]) (Continuous.continuousOn (by fun_prop))
    (fun x hx ↦ hu_d x (by rwa [min_eq_left hdb, max_eq_right hdb] at hx)) hv_d
    (intervalIntegrable_Icc hdb hu'_cont) (Continuous.intervalIntegrable (by fun_prop) d b)
  have hmul : ∫ x in d..b, u' x * (c⁻¹ * E x) = c⁻¹ * ∫ x in d..b, u' x * E x := by
    rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun x _ ↦ by ring
  rw [show (∫ x in d..b, u x * ((x - a : ℝ) : ℂ) * E x) =
      ∫ x in d..b, u x * (((x - a : ℝ) : ℂ) * E x) from integral_congr fun x _ ↦ by ring,
    hibp, hmul]; ring

private lemma norm_integral_sub_mul_quad_tail_le {a d b φ₀ ω K M₁ Mq' : ℝ} (had : a < d)
    (hdb : d ≤ b) (hω : 0 < ω) (hK : 0 < K) (_ : 0 ≤ M₁) (_ : 0 ≤ Mq')
    {g g' : ℝ → ℂ} (hg_cont : ContinuousOn g (Icc d b))
    (hg_deriv : ∀ x ∈ Ioo d b, HasDerivAt g (g' x) x) (hg'_cont : ContinuousOn g' (Icc d b))
    (hbd_d : ‖g d - g a‖ ≤ M₁ * (d - a)) (hbd_b : ‖g b - g a‖ ≤ M₁ * (b - a))
    (hbd_q' : ∀ x ∈ Icc d b, ‖g' x * ((x - a : ℝ) : ℂ) - (g x - g a)‖ ≤ Mq' * (x - a) ^ 2) :
    ‖∫ x in d..b, (g x - g a) *
        cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))‖ ≤
      (2 * M₁ + (b - d) * Mq') / (K * ω) := by
  let E : ℝ → ℂ := fun x ↦ cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))
  let q : ℝ → ℂ := fun x ↦ (g x - g a) / ((x - a : ℝ) : ℂ)
  let q' : ℝ → ℂ := fun x ↦
    (g' x * ((x - a : ℝ) : ℂ) - (g x - g a)) / (((x - a : ℝ) ^ 2 : ℝ) : ℂ)
  have hne : ∀ x ∈ Icc d b, ((x - a : ℝ) : ℂ) ≠ 0 := fun x hx ↦
    Complex.ofReal_ne_zero.mpr (by linarith [hx.1, had])
  have hq_cont : ContinuousOn q (Icc d b) := (hg_cont.sub continuousOn_const).div
    (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn hne
  have hq'_cont : ContinuousOn q' (Icc d b) :=
    ((hg'_cont.mul (Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const)).continuousOn).sub
      (hg_cont.sub continuousOn_const)).div
      (Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).pow 2)).continuousOn
      fun x hx ↦ Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (by linarith [hx.1, had]))
  have hq_d : ∀ x ∈ Ioo d b, HasDerivAt q (q' x) x := fun x hx ↦ by
    have hden : HasDerivAt (fun t : ℝ ↦ ((t - a : ℝ) : ℂ)) 1 x :=
      (((hasDerivAt_id x).sub_const a).ofReal_comp).congr_deriv (by simp)
    refine (((hg_deriv x hx).sub_const (g a)).div hden
      (Complex.ofReal_ne_zero.mpr (by linarith [hx.1, had]))).congr_deriv ?_
    simp only [q', mul_one]; congr 1; push_cast; ring
  have hibp := integral_mul_sub_quad_ibp (a := a) (φ₀ := φ₀) hdb hω hK hq_cont hq_d hq'_cont
  have hrew : ∫ x in d..b, (g x - g a) * E x = ∫ x in d..b, q x * ((x - a : ℝ) : ℂ) * E x :=
    integral_congr fun x hx ↦ by
      rw [uIcc_of_le hdb] at hx; simp only [q, div_mul_cancel₀ _ (hne x hx)]
  have hnorm_c : ‖(I * (K : ℂ) * (ω : ℂ))⁻¹‖ = (K * ω)⁻¹ := by
    rw [norm_inv, show I * (K : ℂ) * (ω : ℂ) = ((K * ω : ℝ) : ℂ) * I by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (mul_pos hK hω).le, Complex.norm_I, mul_one]
  have hqb : ‖q b‖ ≤ M₁ := by
    dsimp only [q]; rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_le_iff₀ (by linarith)]
  have hqd : ‖q d‖ ≤ M₁ := by
    dsimp only [q]; rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_le_iff₀ (by linarith)]
  have hbdy : ‖(I * (K : ℂ) * (ω : ℂ))⁻¹ * (q b * E b - q d * E d)‖ ≤ 2 * M₁ / (K * ω) := by
    rw [norm_mul, hnorm_c]
    have hsub : ‖q b * E b - q d * E d‖ ≤ 2 * M₁ := (norm_sub_le _ _).trans (by
      rw [norm_mul, norm_mul, norm_cexp_I_mul_mul, norm_cexp_I_mul_mul, mul_one, mul_one]
      linarith)
    exact (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (mul_pos hK hω).le)).trans_eq (by ring)
  have hint_rem : ‖(I * (K : ℂ) * (ω : ℂ))⁻¹ * ∫ x in d..b, q' x * E x‖ ≤
      (b - d) * Mq' / (K * ω) := by
    rw [norm_mul, hnorm_c]
    have hconst : ‖∫ x in d..b, q' x * E x‖ ≤ Mq' * |b - d| :=
      norm_integral_le_of_norm_le_const fun x hx ↦ by
        rw [uIoc_of_le hdb] at hx; have hmem : x ∈ Icc d b := ⟨hx.1.le, hx.2⟩
        dsimp only [q']
        rw [norm_mul, norm_cexp_I_mul_mul, mul_one, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _),
          div_le_iff₀ (sq_pos_of_pos (by linarith [hmem.1, had]))]
        exact hbd_q' x hmem
    rw [abs_of_nonneg (sub_nonneg.mpr hdb)] at hconst
    exact (mul_le_mul_of_nonneg_left hconst (inv_nonneg.mpr (mul_pos hK hω).le)).trans_eq
      (by ring)
  change ‖∫ x in d..b, (g x - g a) * E x‖ ≤ _; rw [hrew, hibp]
  exact (norm_sub_le _ _).trans ((add_le_add hbdy hint_rem).trans_eq (by ring))

private lemma norm_integral_sub_mul_quad_left_le {a b φ₀ ω K M₁ M₂ : ℝ} (hab : a < b)
    (hω : 0 < ω) (hK : 0 < K) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {g g' : ℝ → ℂ} (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) (hg'_cont : ContinuousOn g' (Ioc a b))
    (hbd1 : ∀ x ∈ Icc a b, ‖g x - g a‖ ≤ M₁ * (x - a))
    (hbd2 : ∀ x ∈ Ioc a b, ‖g' x * ((x - a : ℝ) : ℂ) - (g x - g a)‖ ≤ M₂ * (x - a) ^ 2) :
    ‖∫ x in a..b, (g x - g a) *
        cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))‖ ≤
      (2 * M₁ + (b - a) * M₂) / (K * ω) := by
  let E : ℝ → ℂ := fun x ↦ cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))
  have hint_full :=
    intervalIntegrable_Icc_sub_mul hab.le (g a) hg_cont (by fun_prop : Continuous E).continuousOn
  let ε : ℕ → ℝ := fun n ↦ (b - a) / ((n : ℝ) + 2)
  have hε_pos (n : ℕ) : 0 < ε n := div_pos (sub_pos.mpr hab) (by positivity)
  have hbound_n (n : ℕ) :
      ‖∫ x in a..b, (g x - g a) * E x‖ ≤ M₁ * (ε n) ^ 2 + (2 * M₁ + (b - a) * M₂) / (K * ω) := by
    have hae : a < a + ε n := by linarith [hε_pos n]
    have heb : a + ε n ≤ b := by
      have hle : ε n ≤ b - a := (div_le_iff₀ (by positivity)).mpr
        (by nlinarith [sub_pos.mpr hab, Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hhead : ‖∫ x in a..(a + ε n), (g x - g a) * E x‖ ≤ M₁ * (ε n) ^ 2 := by
      simpa [add_sub_cancel_left] using
        norm_integral_sub_head_le hae.le heb hM₁ hbd1 (fun x ↦ norm_cexp_I_mul_mul K _)
    have hIoc : Icc (a + ε n) b ⊆ Ioc a b := fun x hx ↦ ⟨by linarith [hx.1, hε_pos n], hx.2⟩
    have htail := norm_integral_sub_mul_quad_tail_le (φ₀ := φ₀) hae heb hω hK hM₁ hM₂
      (hg_cont.mono (Icc_subset_Icc_left hae.le))
      (fun x hx ↦ hg_deriv x ⟨by linarith [hx.1, hε_pos n], hx.2⟩) (hg'_cont.mono hIoc)
      (hbd1 _ ⟨hae.le, heb⟩) (hbd1 _ (right_mem_Icc.mpr hab.le)) (fun x hx ↦ hbd2 x (hIoc hx))
    have hlen : (2 * M₁ + (b - (a + ε n)) * M₂) / (K * ω) ≤ (2 * M₁ + (b - a) * M₂) / (K * ω) :=
      div_le_div_of_nonneg_right (by gcongr) (mul_pos hK hω).le
    rw [← integral_split_of_mem_Icc hae.le heb hint_full]
    exact (norm_add_le _ _).trans (by linarith)
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (by
    simpa using ((tendsto_const_nhds (x := M₁)).mul (hε0.pow 2)).add
      (tendsto_const_nhds (x := (2 * M₁ + (b - a) * M₂) / (K * ω))))
    (Filter.Eventually.of_forall hbound_n)

/-! ### Exact Quadratic Stationary Phase (`Case 1`, `Case 3`, `Case 2`) -/

/-- Cancellation of `√K` and oscillatory prefactors for quadratic stationary phase. -/
lemma sqrt_mul_exp_quad_cancel {φ₀ ω K : ℝ} (hω : 0 < ω) (hK : 0 < K) :
    (Real.sqrt K : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) = Real.sqrt (2 * Real.pi / ω) ∧
    cexp (-I * (K : ℂ) * (φ₀ : ℂ)) * cexp (I * (K : ℂ) * (φ₀ : ℂ)) = 1 := by
  refine ⟨?_, by rw [← Complex.exp_add, show -I * (K : ℂ) * (φ₀ : ℂ) +
      I * (K : ℂ) * (φ₀ : ℂ) = 0 by ring, Complex.exp_zero]⟩
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul hK.le]
  congr 2; field_simp [hK.ne', hω.ne']

private lemma tendsto_sqrt_mul_exp_of_norm_sub_le {φ₀ ω : ℝ} (hω : 0 < ω) {F : ℝ → ℂ} {L : ℂ}
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, 0 < K →
      ‖F K - cexp (I * (K : ℂ) * (φ₀ : ℂ)) * (Real.sqrt (2 * Real.pi / (K * ω)) * L)‖ ≤
        C * (1 / K + 1 / K ^ 2)) :
    Tendsto (fun K : ℝ ↦ Real.sqrt K * cexp (-I * (K : ℂ) * (φ₀ : ℂ)) * F K)
      atTop (𝓝 (Real.sqrt (2 * Real.pi / ω) * L)) := by
  obtain ⟨C, hC_nn, hC⟩ := hbd
  rw [← tendsto_sub_nhds_zero_iff]
  have hlim : Tendsto (fun K : ℝ ↦ (2 * C) * K ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa [neg_div] using (tendsto_const_nhds (x := 2 * C)).mul
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with K hK1
  have hK : 0 < K := by linarith
  obtain ⟨hsqrt, hexp_inv⟩ := sqrt_mul_exp_quad_cancel (φ₀ := φ₀) hω hK
  have hrew : Real.sqrt K * cexp (-I * (K : ℂ) * (φ₀ : ℂ)) * F K -
        Real.sqrt (2 * Real.pi / ω) * L =
      (Real.sqrt K : ℂ) * cexp (-I * (K : ℂ) * (φ₀ : ℂ)) *
        (F K - cexp (I * (K : ℂ) * (φ₀ : ℂ)) * (Real.sqrt (2 * Real.pi / (K * ω)) * L)) := by
    rw [← hsqrt]; nth_rw 1 [← mul_one L]; rw [← hexp_inv]; ring
  rw [hrew, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg K),
    norm_cexp_neg_I_mul_mul, mul_one]
  have hsq : 1 / K ^ 2 ≤ 1 / K := one_div_le_one_div_of_le hK (by nlinarith)
  have hrpow : Real.sqrt K * (1 / K) = K ^ (-1 / 2 : ℝ) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg_one K, ← Real.rpow_add hK]; norm_num
  calc Real.sqrt K * ‖F K - _‖ ≤ Real.sqrt K * (C * (1 / K + 1 / K ^ 2)) :=
        mul_le_mul_of_nonneg_left (hC K hK) (Real.sqrt_nonneg K)
    _ ≤ Real.sqrt K * (C * (2 / K)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith [hsq, show (2 : ℝ) / K = 1 / K + 1 / K by ring])
          hC_nn)
        (Real.sqrt_nonneg K)
    _ = (2 * C) * K ^ (-1 / 2 : ℝ) := by rw [← hrpow]; ring

/-- **Quadratic stationary phase, Case 1 (`x₀ = a < b`), quantitative `O(K⁻¹)` error bound**. -/
theorem norm_integral_quadPhase_left_sub_le {a b φ₀ ω : ℝ} (hab : a < b) (hω : 0 < ω)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, 0 < K →
      ‖(∫ x in a..b, f x * Complex.exp (Complex.I * (K : ℂ) *
            ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))) -
          Complex.exp (Complex.I * (K : ℂ) * (φ₀ : ℂ)) *
            ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) *
              Complex.exp (Complex.I * Real.pi / 4) * f a)‖ ≤
        C * (1 / K + 1 / K ^ 2) := by
  let f' := derivWithin f (Icc a b); let f'' := derivWithin f' (Icc a b)
  have hf_diff := hf.differentiableOn (by norm_num)
  have hf'_c1 := contDiffOn_derivWithin_Icc hab hf
  have hf'_diff := hf'_c1.differentiableOn one_ne_zero
  have hf''_cont := hf'_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_norm_bound_Icc hab.le hf'_c1.continuousOn
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_norm_bound_Icc hab.le hf''_cont
  have hbd1 : ∀ x ∈ Icc a b, ‖f x - f a‖ ≤ M₁ * (x - a) := fun x hx ↦
    norm_sub_le_of_deriv_le (fun t ht ↦ (hf_diff t ht).hasDerivWithinAt) hM₁ hx
  have hbd2 : ∀ x ∈ Ioc a b,
      ‖f' x * ((x - a : ℝ) : ℂ) - (f x - f a)‖ ≤ (M₂ / 2) * (x - a) ^ 2 := fun x hx ↦ by
    let h : ℝ → ℂ := fun t ↦ f' t * ((t - a : ℝ) : ℂ) - (f t - f a)
    have hh_d : ∀ t ∈ Icc a b, HasDerivWithinAt h (f'' t * ((t - a : ℝ) : ℂ)) (Icc a b) t :=
      fun t ht ↦ ((((hf'_diff t ht).hasDerivWithinAt).mul
        (((hasDerivWithinAt_id t (Icc a b)).sub_const a).ofReal_comp)).sub
        ((hf_diff t ht).hasDerivWithinAt.sub_const (f a))).congr_deriv
        (by simp only [f'', f', id_eq, Complex.ofReal_one, mul_one]; ring)
    have hres := norm_sub_le_of_deriv_le_mul_pow (k := 1) (C := M₂) hM₂_nn hh_d
      (hf''_cont.mul (Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const)).continuousOn)
      (fun t ht ↦ by
        rw [pow_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.1)]
        exact mul_le_mul_of_nonneg_right (hM₂ t ht) (sub_nonneg.mpr ht.1)) ⟨hx.1.le, hx.2⟩
    rw [show h a = 0 by simp [h], sub_zero] at hres; exact hres.trans_eq (by norm_num)
  let C : ℝ := ‖f a‖ * (1 / (ω * (b - a)) + 2 / (ω ^ 2 * (b - a) ^ 3)) +
    (2 * M₁ + (b - a) * (M₂ / 2)) / ω
  refine ⟨C, by positivity, fun K hK ↦ ?_⟩
  let E : ℝ → ℂ := fun x ↦ cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))
  have hE_cont : Continuous E := by fun_prop
  have hdecomp : (∫ x in a..b, f x * E x) =
      f a * (∫ x in a..b, E x) + ∫ x in a..b, (f x - f a) * E x := by
    rw [show (fun x ↦ f x * E x) = fun x ↦ f a * E x + (f x - f a) * E x from
        funext fun x ↦ by ring,
      integral_add ((hE_cont.intervalIntegrable a b).const_mul (f a))
        (intervalIntegrable_Icc_sub_mul hab.le (f a) hf.continuousOn hE_cont.continuousOn),
      intervalIntegral.integral_const_mul]
  have hconst_err := norm_integral_exp_I_quad_left_sub_le (φ₀ := φ₀) hab hω hK
  have hrem_err := norm_integral_sub_mul_quad_left_le (φ₀ := φ₀) hab hω hK hM₁_nn (by positivity)
    hf.continuousOn (fun x hx ↦ (hf_diff x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)) (hf'_c1.continuousOn.mono Ioc_subset_Icc_self) hbd1 hbd2
  rw [show (∫ x in a..b, f x * E x) - cexp (I * (K : ℂ) * (φ₀ : ℂ)) *
        ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) * cexp (I * Real.pi / 4) * f a) =
      f a * ((∫ x in a..b, E x) - cexp (I * (K : ℂ) * (φ₀ : ℂ)) *
        ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) * cexp (I * Real.pi / 4))) +
      ∫ x in a..b, (f x - f a) * E x by rw [hdecomp]; ring]
  have h1 : ‖f a‖ * ‖(∫ x in a..b, E x) - cexp (I * (K : ℂ) * (φ₀ : ℂ)) *
        ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) * cexp (I * Real.pi / 4))‖ ≤
      ‖f a‖ * (1 / (ω * (b - a)) * (1 / K) + 2 / (ω ^ 2 * (b - a) ^ 3) * (1 / K ^ 2)) :=
    mul_le_mul_of_nonneg_left (hconst_err.trans_eq (by
      field_simp [hK.ne', hω.ne', (sub_pos.mpr hab).ne'])) (norm_nonneg (f a))
  have h2 : ‖∫ x in a..b, (f x - f a) * E x‖ ≤ ((2 * M₁ + (b - a) * (M₂ / 2)) / ω) * (1 / K) :=
    hrem_err.trans_eq (by ring)
  refine (norm_add_le _ _).trans ?_; rw [norm_mul]
  have : 0 ≤ ‖f a‖ * (1 / (ω * (b - a))) * (1 / K ^ 2) := by positivity
  have : 0 ≤ ‖f a‖ * (2 / (ω ^ 2 * (b - a) ^ 3)) * (1 / K) := by positivity
  have : 0 ≤ ((2 * M₁ + (b - a) * (M₂ / 2)) / ω) * (1 / K ^ 2) := by positivity
  dsimp [C]; linarith

/-- **Quadratic stationary phase, Case 1 (`x₀ = a < b`), leading order `K^{-1/2}`**. -/
theorem tendsto_integral_quadPhase_left {a b φ₀ ω : ℝ} (hab : a < b) (hω : 0 < ω)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    Tendsto (fun K : ℝ ↦ Real.sqrt K * Complex.exp (-Complex.I * (K : ℂ) * (φ₀ : ℂ)) *
        ∫ x in a..b, f x * Complex.exp (Complex.I * (K : ℂ) *
          ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))) atTop
      (𝓝 ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / ω) * Complex.exp (Complex.I * Real.pi / 4) *
        f a)) := by
  have h := tendsto_sqrt_mul_exp_of_norm_sub_le (φ₀ := φ₀) hω
    (L := (1 / 2 : ℂ) * cexp (I * Real.pi / 4) * f a)
    (by obtain ⟨C, hC, hbd⟩ := norm_integral_quadPhase_left_sub_le (φ₀ := φ₀) hab hω hf
        exact ⟨C, hC, fun K hK ↦ by simpa only [mul_left_comm, mul_assoc] using hbd K hK⟩)
  simpa only [mul_left_comm, mul_assoc] using h

private def quadVanishG1 (a : ℝ) (f f' f'' : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x = a then f'' a / 2 else (f' x * ((x - a : ℝ) : ℂ) - f x) / (((x - a : ℝ) ^ 2 : ℝ) : ℂ)

private lemma quadVanishG1_props {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 3 f (Icc a b)) (hfa : f a = 0)
    (hf'a : derivWithin f (Icc a b) a = 0) :
    let f' := derivWithin f (Icc a b); let f'' := derivWithin f' (Icc a b)
    let g₁ := quadVanishG1 a f f' f''
    let g₁' : ℝ → ℂ := fun x ↦ (f'' x * (((x - a : ℝ) ^ 2 : ℝ) : ℂ) -
      2 * (f' x * ((x - a : ℝ) : ℂ) - f x)) / (((x - a : ℝ) ^ 3 : ℝ) : ℂ)
    ∃ M₂ M₃ : ℝ, 0 ≤ M₂ ∧ 0 ≤ M₃ ∧ (∀ x ∈ Icc a b, ‖f x‖ ≤ (M₂ / 2) * (x - a) ^ 2) ∧
      (∀ x ∈ Icc a b, ‖g₁ x - g₁ a‖ ≤ (M₃ / 3) * (x - a)) ∧ (∀ x ∈ Ioc a b, ‖g₁' x‖ ≤ M₃ / 3) ∧
      ContinuousOn g₁ (Icc a b) ∧ ContinuousOn g₁' (Ioc a b) ∧
      ∀ x ∈ Ioo a b, HasDerivAt g₁ (g₁' x) x := by
  intro f' f'' g₁ g₁'; let f''' := derivWithin f'' (Icc a b)
  have hf_diff := hf.differentiableOn (by norm_num)
  have hf'_c2 := contDiffOn_derivWithin_Icc hab hf
  have hf'_diff := hf'_c2.differentiableOn (by norm_num)
  have hf''_c1 := contDiffOn_derivWithin_Icc hab hf'_c2
  have hf''_diff := hf''_c1.differentiableOn one_ne_zero
  have hf'''_cont := hf''_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_norm_bound_Icc hab.le hf''_c1.continuousOn
  obtain ⟨M₃, hM₃_nn, hM₃⟩ := exists_norm_bound_Icc hab.le hf'''_cont
  have hf'_bd (x : ℝ) (hx : x ∈ Icc a b) : ‖f' x‖ ≤ M₂ * (x - a) := by
    have h := norm_sub_le_of_deriv_le (fun t ht ↦ (hf'_diff t ht).hasDerivWithinAt) hM₂ hx
    change ‖f' x - f' a‖ ≤ M₂ * (x - a) at h; rwa [show f' a = 0 from hf'a, sub_zero] at h
  have hf_bd (x : ℝ) (hx : x ∈ Icc a b) : ‖f x‖ ≤ (M₂ / 2) * (x - a) ^ 2 := by
    simpa [hfa] using (norm_sub_le_of_deriv_le_mul_pow (k := 1) (C := M₂) hM₂_nn
      (fun t ht ↦ (hf_diff t ht).hasDerivWithinAt) hf'_c2.continuousOn
      (fun t ht ↦ by simpa only [pow_one] using hf'_bd t ht) hx).trans_eq (by norm_num)
  let subC : ℝ → ℂ := fun t ↦ ((t - a : ℝ) : ℂ)
  have hsubC : Continuous subC :=
    Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)
  have hg1a : g₁ a = f'' a / 2 := by simp [g₁, quadVanishG1]
  have hg₁_bd (x : ℝ) (hx : x ∈ Icc a b) : ‖g₁ x - g₁ a‖ ≤ (M₃ / 3) * (x - a) := by
    rcases eq_or_lt_of_le hx.1 with rfl | hxa; · simp
    let R : ℝ → ℂ := fun t ↦ f' t * subC t - f t - f'' a / 2 * (((t - a : ℝ) ^ 2 : ℝ) : ℂ)
    have hR_d : ∀ t ∈ Icc a b, HasDerivWithinAt R ((f'' t - f'' a) * subC t) (Icc a b) t :=
      fun t ht ↦ ((((hf'_diff t ht).hasDerivWithinAt.mul
          (((hasDerivWithinAt_id t (Icc a b)).sub_const a).ofReal_comp)).sub
        (hf_diff t ht).hasDerivWithinAt).sub
        (((((hasDerivWithinAt_id t (Icc a b)).sub_const a).pow 2).ofReal_comp).const_mul
          (f'' a / 2))).congr_deriv (by
        simp only [subC, f'', f', id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one,
          Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub]; ring)
    have hR_bd := norm_sub_le_of_deriv_le_mul_pow (k := 2) (C := M₃) hM₃_nn hR_d
      ((hf''_c1.continuousOn.sub continuousOn_const).mul hsubC.continuousOn) (fun t ht ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.1), sq]
        exact (mul_le_mul_of_nonneg_right
          (norm_sub_le_of_deriv_le (fun u hu ↦ (hf''_diff u hu).hasDerivWithinAt) hM₃ ht)
          (sub_nonneg.mpr ht.1)).trans_eq (by ring)) hx
    rw [show R a = 0 by simp [R, subC, hfa, show f' a = 0 from hf'a], sub_zero,
      show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at hR_bd
    have hne : (((x - a : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (sub_pos.mpr hxa).ne')
    rw [show g₁ x - g₁ a = R x / (((x - a : ℝ) ^ 2 : ℝ) : ℂ) by
        rw [hg1a, show g₁ x = (f' x * subC x - f x) / (((x - a : ℝ) ^ 2 : ℝ) : ℂ) from
          ite_eq_right_iff.mpr fun h ↦ absurd h hxa.ne']
        dsimp only [R, subC]; field_simp [hne],
      norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hxa))]
    exact hR_bd.trans_eq (by ring)
  have hg₁'_bd (x : ℝ) (hx : x ∈ Ioc a b) : ‖g₁' x‖ ≤ M₃ / 3 := by
    let N : ℝ → ℂ := fun t ↦ f'' t * (((t - a : ℝ) ^ 2 : ℝ) : ℂ) - 2 * (f' t * subC t - f t)
    have hN_d : ∀ t ∈ Icc a b,
        HasDerivWithinAt N (f''' t * (((t - a : ℝ) ^ 2 : ℝ) : ℂ)) (Icc a b) t := fun t ht ↦
      (((hf''_diff t ht).hasDerivWithinAt.mul
          ((((hasDerivWithinAt_id t (Icc a b)).sub_const a).pow 2).ofReal_comp)).sub
        (((((hf'_diff t ht).hasDerivWithinAt.mul
            (((hasDerivWithinAt_id t (Icc a b)).sub_const a).ofReal_comp)).sub
          (hf_diff t ht).hasDerivWithinAt)).const_mul 2)).congr_deriv (by
        simp only [f''', f'', f', id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
          pow_one, mul_one, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_pow, Complex.ofReal_sub]; ring)
    have hN_bd := norm_sub_le_of_deriv_le_mul_pow (k := 2) (C := M₃) hM₃_nn hN_d
      (hf'''_cont.mul (Complex.continuous_ofReal.comp
        ((continuous_id.sub continuous_const).pow 2)).continuousOn) (fun t ht ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hM₃ t ht) (sq_nonneg _)) ⟨hx.1.le, hx.2⟩
    rw [show N a = 0 by simp [N, subC, hfa, show f' a = 0 from hf'a], sub_zero,
      show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at hN_bd
    rw [show g₁' x = N x / (((x - a : ℝ) ^ 3 : ℝ) : ℂ) from rfl, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.1.le) 3),
      div_le_iff₀ (pow_pos (sub_pos.mpr hx.1) 3)]
    exact hN_bd
  have hg₁_cont : ContinuousOn g₁ (Icc a b) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hxa
    · rw [Metric.continuousWithinAt_iff]; intro ε hε; have hpos : 0 < M₃ / 3 + 1 := by positivity
      refine ⟨ε / (M₃ / 3 + 1), div_pos hε hpos, fun y hy hd ↦ ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)] at hd
      calc dist (g₁ y) (g₁ a) = ‖g₁ y - g₁ a‖ := dist_eq_norm _ _
        _ ≤ (M₃ / 3) * (y - a) := hg₁_bd y hy
        _ ≤ (M₃ / 3 + 1) * (y - a) := by nlinarith [hy.1]
        _ < ε := (mul_lt_mul_of_pos_left hd hpos).trans_eq (mul_div_cancel₀ ε hpos.ne')
    · have hcont_Ioc : ContinuousOn g₁ (Ioc a b) :=
        ((((hf'_c2.continuousOn.mono Ioc_subset_Icc_self).mul hsubC.continuousOn).sub
          (hf.continuousOn.mono Ioc_subset_Icc_self)).div (hsubC.pow 2).continuousOn
          (fun t ht ↦ pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht.1).ne'))).congr
          fun t ht ↦ by
            simp only [g₁, quadVanishG1, subC, Complex.ofReal_pow]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h ht.1.ne'
      exact (hcont_Ioc x ⟨hxa, hx.2⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
        (mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hxa, fun y ⟨hy1, hy2⟩ ↦ ⟨hy1, hy2.2⟩⟩))
  have hg₁'_cont : ContinuousOn g₁' (Ioc a b) :=
    (((hf''_c1.continuousOn.mono Ioc_subset_Icc_self).mul (hsubC.pow 2).continuousOn).sub
      ((continuousOn_const (c := (2 : ℂ))).mul
        (((hf'_c2.continuousOn.mono Ioc_subset_Icc_self).mul hsubC.continuousOn).sub
          (hf.continuousOn.mono Ioc_subset_Icc_self)))).div (hsubC.pow 3).continuousOn
      (fun t ht ↦ pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht.1).ne'))
    |>.congr fun t _ ↦ by
      simp only [g₁', f', f'', subC, Pi.div_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
        Complex.ofReal_pow]
  have hg₁_d (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt g₁ (g₁' x) x := by
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hnum : HasDerivAt (fun t : ℝ ↦ f' t * ((t - a : ℝ) : ℂ) - f t)
        (f'' x * ((x - a : ℝ) : ℂ)) x := by
      have hd1 := ((hf'_diff x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt hnhds).mul
        (((hasDerivAt_id x).sub_const a).ofReal_comp)
      refine (hd1.sub ((hf_diff x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
        hnhds)).congr_deriv ?_; simp only [id_eq, Complex.ofReal_one, mul_one]; ring
    have hden : HasDerivAt (fun t : ℝ ↦ (((t - a : ℝ) ^ 2 : ℝ) : ℂ))
        (((2 * (x - a) : ℝ) : ℂ)) x :=
      ((((hasDerivAt_id x).sub_const a).pow 2).congr_deriv (by simp [id_eq])).ofReal_comp
    have hne : (((x - a : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (sub_pos.mpr hx.1).ne')
    have hne' : ((x : ℂ) - (a : ℂ)) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hx.1.ne')
    exact ((hnum.div hden hne).congr_deriv (by simp only [g₁']; push_cast; field_simp [hne']))
      |>.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hx.1] with t ht
        simp only [g₁, quadVanishG1, Pi.div_apply, Complex.ofReal_pow]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne')
  exact ⟨M₂, M₃, hM₂_nn, hM₃_nn, hf_bd, hg₁_bd, hg₁'_bd, hg₁_cont, hg₁'_cont, hg₁_d⟩

private lemma quadVanish_ibp_eq {a b φ₀ ω K M₂ M₃ : ℝ} (hab : a < b) (hω : 0 < ω) (hK : 0 < K)
    {f : ℝ → ℂ} (hf_cont : ContinuousOn f (Icc a b)) (hf_diff : DifferentiableOn ℝ f (Icc a b))
    (hfb : f b = 0) (hf_bd : ∀ x ∈ Icc a b, ‖f x‖ ≤ (M₂ / 2) * (x - a) ^ 2) :
    let f' := derivWithin f (Icc a b); let f'' := derivWithin f' (Icc a b)
    let g₁ := quadVanishG1 a f f' f''
    ContinuousOn g₁ (Icc a b) → (∀ x ∈ Icc a b, ‖g₁ x - g₁ a‖ ≤ (M₃ / 3) * (x - a)) →
    (∫ x in a..b, f x * cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))) =
      (I / ((K : ℂ) * (ω : ℂ))) *
        ∫ x in a..b, g₁ x * cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ)) := by
  intro f' f'' g₁ hg₁_cont hg₁_bd
  have hM₂ : 0 ≤ M₂ := by
    have := (norm_nonneg (f b)).trans (hf_bd b (right_mem_Icc.mpr hab.le))
    nlinarith [sq_pos_of_pos (sub_pos.mpr hab)]
  have hM₃ : 0 ≤ M₃ := by
    have := (norm_nonneg (g₁ b - g₁ a)).trans (hg₁_bd b (right_mem_Icc.mpr hab.le))
    nlinarith [sub_pos.mpr hab]
  let E : ℝ → ℂ := fun x ↦ cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))
  have hE_cont : Continuous E := by fun_prop
  have hint_L := intervalIntegrable_Icc_mul hab.le hf_cont hE_cont.continuousOn
  have hint_R := intervalIntegrable_Icc_mul hab.le hg₁_cont hE_cont.continuousOn
  let ε : ℕ → ℝ := fun n ↦ (b - a) / ((n : ℝ) + 2)
  have hε_pos (n : ℕ) : 0 < ε n := div_pos (sub_pos.mpr hab) (by positivity)
  have h_diff_n (n : ℕ) :
      ‖(∫ x in a..b, f x * E x) - (I / ((K : ℂ) * (ω : ℂ))) * ∫ x in a..b, g₁ x * E x‖ ≤
        ((M₂ / 2) * (ε n) ^ 3 + (1 / (K * ω)) * (M₂ / 2 * ε n) +
          (1 / (K * ω)) * ((‖f'' a / 2‖ + M₃ / 3 * (b - a)) * ε n)) := by
    have hae : a ≤ a + ε n := by linarith [hε_pos n]
    have heb : a + ε n ≤ b := by
      have hle : ε n ≤ b - a := (div_le_iff₀ (by positivity)).mpr
        (by nlinarith [sub_pos.mpr hab, Nat.cast_nonneg (α := ℝ) n])
      linarith
    let h : ℝ → ℂ := fun x ↦ f x / ((x - a : ℝ) : ℂ)
    have hh_cont : ContinuousOn h (Icc (a + ε n) b) :=
      (hf_cont.mono (Icc_subset_Icc_left hae)).div
        (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
        (fun x hx ↦ Complex.ofReal_ne_zero.mpr (by linarith [hx.1, hε_pos n]))
    have hh_d : ∀ x ∈ Ioo (a + ε n) b, HasDerivAt h (g₁ x) x := fun x hx ↦ by
      have hxa : 0 < x - a := by linarith [hx.1, hε_pos n]
      have hdf := (hf_diff x ⟨by linarith, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds (by linarith) hx.2)
      have hden : HasDerivAt (fun t : ℝ ↦ ((t - a : ℝ) : ℂ)) 1 x :=
        (((hasDerivAt_id x).sub_const a).ofReal_comp).congr_deriv (by simp)
      refine (hdf.div hden (Complex.ofReal_ne_zero.mpr hxa.ne')).congr_deriv ?_
      dsimp only [g₁]
      rw [quadVanishG1, ite_eq_right_iff.mpr fun heq ↦ absurd (sub_eq_zero.mpr heq) hxa.ne']
      simp only [f', mul_one]; congr 1; push_cast; ring
    have hibp_tail := integral_mul_sub_quad_ibp (a := a) (φ₀ := φ₀) heb hω hK hh_cont hh_d
      (hg₁_cont.mono (Icc_subset_Icc_left hae))
    have hrew : ∫ x in (a + ε n)..b, f x * E x =
        ∫ x in (a + ε n)..b, h x * ((x - a : ℝ) : ℂ) * E x :=
      integral_congr fun x hx ↦ by
        rw [uIcc_of_le heb] at hx; dsimp only [h]
        rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by linarith [hx.1, hε_pos n]))]
    have hcinv : -(I * (K : ℂ) * (ω : ℂ))⁻¹ = I / ((K : ℂ) * (ω : ℂ)) := by
      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    have hid : ∫ x in (a + ε n)..b, f x * E x =
        -(I * (K : ℂ) * (ω : ℂ))⁻¹ * (h (a + ε n) * E (a + ε n)) +
          (I / ((K : ℂ) * (ω : ℂ))) * ∫ x in (a + ε n)..b, g₁ x * E x := by
      rw [hrew, hibp_tail, show h b = 0 by simp [h, hfb], zero_mul, zero_sub, ← hcinv]; ring
    have hheadL : ‖∫ x in a..(a + ε n), f x * E x‖ ≤ (M₂ / 2) * (ε n) ^ 3 := by
      have hconst : ‖∫ x in a..(a + ε n), f x * E x‖ ≤ ((M₂ / 2) * (ε n) ^ 2) * |(a + ε n) - a| :=
        norm_integral_le_of_norm_le_const fun x hx ↦ by
          rw [uIoc_of_le hae] at hx; rw [norm_mul, norm_cexp_I_mul_mul, mul_one]
          exact (hf_bd x ⟨hx.1.le, hx.2.trans heb⟩).trans (mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith [hx.1, hε_pos n]) (by linarith [hx.2])) (by positivity))
      rw [add_sub_cancel_left, abs_of_pos (hε_pos n)] at hconst; exact hconst.trans_eq (by ring)
    have hnorm_fac : ‖I / ((K : ℂ) * (ω : ℂ))‖ = 1 / (K * ω) := by
      rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hK.le, Real.norm_of_nonneg hω.le]
    have hheadR : ‖(I / ((K : ℂ) * (ω : ℂ))) * ∫ x in a..(a + ε n), g₁ x * E x‖ ≤
        (1 / (K * ω)) * ((‖f'' a / 2‖ + M₃ / 3 * (b - a)) * ε n) := by
      rw [norm_mul, hnorm_fac]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hconst : ‖∫ x in a..(a + ε n), g₁ x * E x‖ ≤
          (‖f'' a / 2‖ + M₃ / 3 * (b - a)) * |(a + ε n) - a| :=
        norm_integral_le_of_norm_le_const fun x hx ↦ by
          rw [uIoc_of_le hae] at hx; rw [norm_mul, norm_cexp_I_mul_mul, mul_one]
          have hmem : x ∈ Icc a b := ⟨hx.1.le, hx.2.trans heb⟩
          have htri : ‖g₁ x‖ ≤ ‖g₁ x - g₁ a‖ + ‖g₁ a‖ := by
            simpa using norm_add_le (g₁ x - g₁ a) (g₁ a)
          have hg1a' : g₁ a = f'' a / 2 := by simp [g₁, quadVanishG1]
          have hsub := hg₁_bd x hmem; rw [hg1a'] at htri hsub
          linarith [htri, hsub, mul_le_mul_of_nonneg_left
            (by linarith [hmem.2] : x - a ≤ b - a) (by positivity : 0 ≤ M₃ / 3)]
      rwa [add_sub_cancel_left, abs_of_pos (hε_pos n)] at hconst
    have hha : ‖-(I * (K : ℂ) * (ω : ℂ))⁻¹ * (h (a + ε n) * E (a + ε n))‖ ≤
        (1 / (K * ω)) * (M₂ / 2 * ε n) := by
      have hh_bd : ‖h (a + ε n)‖ ≤ M₂ / 2 * ε n := by
        rw [show h (a + ε n) = f (a + ε n) / ((ε n : ℝ) : ℂ) by simp [h, add_sub_cancel_left],
          norm_div, Complex.norm_real, Real.norm_of_nonneg (hε_pos n).le, div_le_iff₀ (hε_pos n)]
        have := hf_bd (a + ε n) ⟨hae, heb⟩; rwa [add_sub_cancel_left, sq, ← mul_assoc] at this
      rw [norm_mul, norm_mul, hcinv, hnorm_fac, norm_cexp_I_mul_mul, mul_one]
      exact mul_le_mul_of_nonneg_left hh_bd (by positivity)
    rw [show (∫ x in a..b, f x * E x) - (I / ((K : ℂ) * (ω : ℂ))) * ∫ x in a..b, g₁ x * E x =
        (∫ x in a..(a + ε n), f x * E x) +
          (-(I * (K : ℂ) * (ω : ℂ))⁻¹ * (h (a + ε n) * E (a + ε n))) -
          (I / ((K : ℂ) * (ω : ℂ))) * ∫ x in a..(a + ε n), g₁ x * E x by
      rw [← integral_split_of_mem_Icc hae heb hint_L, ← integral_split_of_mem_Icc hae heb hint_R,
        hid]; ring]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hheadL hha))
      hheadR)
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hRHS0 : Tendsto (fun n : ℕ ↦ ((M₂ / 2) * (ε n) ^ 3 + (1 / (K * ω)) * (M₂ / 2 * ε n) +
      (1 / (K * ω)) * ((‖f'' a / 2‖ + M₃ / 3 * (b - a)) * ε n))) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := M₂ / 2)).mul (hε0.pow 3)).add
      ((tendsto_const_nhds (x := 1 / (K * ω))).mul
        ((tendsto_const_nhds (x := M₂ / 2)).mul hε0))).add
      ((tendsto_const_nhds (x := 1 / (K * ω))).mul
        ((tendsto_const_nhds (x := ‖f'' a / 2‖ + M₃ / 3 * (b - a))).mul hε0))
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hRHS0 (Filter.Eventually.of_forall h_diff_n))
    (norm_nonneg _)))

private lemma quadVanish_g1_tendsto {a b φ₀ ω M₃ : ℝ} (hab : a < b) (hω : 0 < ω) (hM₃ : 0 ≤ M₃)
    {g₁ g₁' : ℝ → ℂ} (hg₁_cont : ContinuousOn g₁ (Icc a b))
    (hg₁'_cont : ContinuousOn g₁' (Ioc a b)) (hg₁_d : ∀ x ∈ Ioo a b, HasDerivAt g₁ (g₁' x) x)
    (hg₁_bd : ∀ x ∈ Icc a b, ‖g₁ x - g₁ a‖ ≤ (M₃ / 3) * (x - a))
    (hg₁'_bd : ∀ x ∈ Ioc a b, ‖g₁' x‖ ≤ M₃ / 3) :
    Tendsto
      (fun K : ℝ ↦ Real.sqrt K * cexp (-I * (K : ℂ) * (φ₀ : ℂ)) *
        ∫ x in a..b, g₁ x * cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / ω) * cexp (I * Real.pi / 4) * g₁ a)) := by
  let C₂ : ℝ := M₃ / 3 + (2 * (M₃ / 3) + (b - a) * (2 * (M₃ / 3))) / ω
  have hconst_lim :=
    tendsto_integral_quadPhase_left (φ₀ := φ₀) hab hω (contDiffOn_const (c := g₁ a))
  have hrem_lim : Tendsto
      (fun K : ℝ ↦ Real.sqrt K * cexp (-I * (K : ℂ) * (φ₀ : ℂ)) *
        ∫ x in a..b, (g₁ x - g₁ a) * cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 0) := by
    have hδ0 : Tendsto (fun K : ℝ ↦ K ^ (-1 / 3 : ℝ)) atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
    have hlim6 : Tendsto (fun K : ℝ ↦ C₂ * K ^ (-1 / 6 : ℝ)) atTop (𝓝 0) := by
      simpa [neg_div] using (tendsto_const_nhds (x := C₂)).mul
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6))
    refine squeeze_zero_norm' ?_ hlim6
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hδ0.eventually (eventually_lt_nhds (sub_pos.mpr hab))] with K hK1 hδ_lt
    have hK : 0 < K := by linarith
    let δ : ℝ := K ^ (-1 / 3 : ℝ); have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hK _
    have hδ_lt1 : δ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hK1 (by norm_num)
    have had : a < a + δ := by linarith
    have hdb : a + δ ≤ b := by dsimp only [δ]; linarith
    let E : ℝ → ℂ := fun x ↦ cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))
    have hhead : ‖∫ x in a..(a + δ), (g₁ x - g₁ a) * E x‖ ≤ M₃ / 3 * K ^ (-2 / 3 : ℝ) := by
      have hconst : ‖∫ x in a..(a + δ), (g₁ x - g₁ a) * E x‖ ≤ (M₃ / 3 * δ) * |(a + δ) - a| :=
        norm_integral_le_of_norm_le_const fun x hx ↦ by
          rw [uIoc_of_le had.le] at hx; rw [norm_mul, norm_cexp_I_mul_mul, mul_one]
          exact (hg₁_bd x ⟨hx.1.le, hx.2.trans hdb⟩).trans
            (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity))
      rw [add_sub_cancel_left, abs_of_pos hδ_pos] at hconst
      have hδ2 : δ * δ = K ^ (-2 / 3 : ℝ) := by
        dsimp only [δ]; rw [← sq, ← Real.rpow_two, ← Real.rpow_mul hK.le]; norm_num
      exact hconst.trans_eq (by rw [mul_assoc, hδ2])
    have hIoc : Icc (a + δ) b ⊆ Ioc a b := fun x hx ↦ ⟨by linarith [hx.1, hδ_pos], hx.2⟩
    have hq'_bd (x : ℝ) (hx : x ∈ Icc (a + δ) b) :
        ‖g₁' x * ((x - a : ℝ) : ℂ) - (g₁ x - g₁ a)‖ ≤ (2 * (M₃ / 3) / δ) * (x - a) ^ 2 := by
      have hxa_pos : 0 < x - a := by linarith [hx.1, hδ_pos]
      have hsq : 2 * (M₃ / 3) * (x - a) ≤ (2 * (M₃ / 3) / δ) * (x - a) ^ 2 :=
        calc 2 * (M₃ / 3) * (x - a) = (2 * (M₃ / 3) * (x - a)) * 1 := by ring
          _ ≤ (2 * (M₃ / 3) * (x - a)) * ((x - a) / δ) :=
            mul_le_mul_of_nonneg_left ((one_le_div hδ_pos).mpr (by linarith [hx.1]))
              (by positivity)
          _ = (2 * (M₃ / 3) / δ) * (x - a) ^ 2 := by ring
      calc ‖g₁' x * ((x - a : ℝ) : ℂ) - (g₁ x - g₁ a)‖
          ≤ ‖g₁' x‖ * (x - a) + ‖g₁ x - g₁ a‖ := (norm_sub_le _ _).trans_eq (by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hxa_pos.le])
        _ ≤ M₃ / 3 * (x - a) + M₃ / 3 * (x - a) := add_le_add
            (mul_le_mul_of_nonneg_right (hg₁'_bd x (hIoc hx)) hxa_pos.le)
            (hg₁_bd x ⟨by linarith [hx.1], hx.2⟩)
        _ ≤ (2 * (M₃ / 3) / δ) * (x - a) ^ 2 := by linarith
    have htail := norm_integral_sub_mul_quad_tail_le (φ₀ := φ₀) had hdb hω hK (by positivity)
      (by positivity) (hg₁_cont.mono (Icc_subset_Icc_left had.le))
      (fun x hx ↦ hg₁_d x ⟨by linarith [hx.1, hδ_pos], hx.2⟩) (hg₁'_cont.mono hIoc)
      (hg₁_bd _ ⟨had.le, hdb⟩) (hg₁_bd _ (right_mem_Icc.mpr hab.le)) hq'_bd
    have hKδ : 1 / (K * δ) = K ^ (-2 / 3 : ℝ) := by
      dsimp only [δ]; rw [one_div, mul_inv, ← Real.rpow_neg_one K, ← Real.rpow_neg hK.le,
        ← Real.rpow_add hK]; congr 1; norm_num
    have hK1_le : 1 / K ≤ K ^ (-2 / 3 : ℝ) := by
      rw [← hKδ]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have htail2 : ‖∫ x in (a + δ)..b, (g₁ x - g₁ a) * E x‖ ≤
        (2 * (M₃ / 3) + (b - a) * (2 * (M₃ / 3))) / ω * K ^ (-2 / 3 : ℝ) := by
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
      calc ‖∫ x in (a + δ)..b, (g₁ x - g₁ a) * E x‖
          ≤ (2 * (M₃ / 3) + (b - (a + δ)) * (2 * (M₃ / 3) / δ)) / (K * ω) := htail
        _ ≤ (2 * (M₃ / 3) + (b - a) * (2 * (M₃ / 3) / δ)) / (K * ω) :=
          div_le_div_of_nonneg_right (by gcongr) (mul_pos hK hω).le
        _ = 2 * (M₃ / 3) / ω * (1 / K) + (b - a) * (2 * (M₃ / 3)) / ω * (1 / (K * δ)) := by
          field_simp [hK.ne', hω.ne', hδ_pos.ne']
        _ ≤ 2 * (M₃ / 3) / ω * K ^ (-2 / 3 : ℝ) +
              (b - a) * (2 * (M₃ / 3)) / ω * K ^ (-2 / 3 : ℝ) := by rw [hKδ]; gcongr
        _ = (2 * (M₃ / 3) + (b - a) * (2 * (M₃ / 3))) / ω * K ^ (-2 / 3 : ℝ) := by ring
    have hfull : ‖∫ x in a..b, (g₁ x - g₁ a) * E x‖ ≤ C₂ * K ^ (-2 / 3 : ℝ) := by
      rw [← integral_split_of_mem_Icc had.le hdb (intervalIntegrable_Icc_sub_mul hab.le (g₁ a)
        hg₁_cont (by fun_prop : Continuous E).continuousOn)]
      refine (norm_add_le _ _).trans ?_
      linarith [hhead, htail2, show C₂ * K ^ (-2 / 3 : ℝ) = M₃ / 3 * K ^ (-2 / 3 : ℝ) +
        (2 * (M₃ / 3) + (b - a) * (2 * (M₃ / 3))) / ω * K ^ (-2 / 3 : ℝ) by dsimp [C₂]; ring]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg K),
      norm_cexp_neg_I_mul_mul, mul_one]
    have hpow : Real.sqrt K * K ^ (-2 / 3 : ℝ) = K ^ (-1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hK]; congr 1; norm_num
    exact (mul_le_mul_of_nonneg_left hfull (Real.sqrt_nonneg K)).trans_eq (by rw [← hpow]; ring)
  rw [show (fun K : ℝ ↦ Real.sqrt K * cexp (-I * (K : ℂ) * (φ₀ : ℂ)) *
        ∫ x in a..b, g₁ x * cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))) =
      fun K : ℝ ↦ Real.sqrt K * cexp (-I * (K : ℂ) * (φ₀ : ℂ)) *
        (∫ x in a..b, g₁ a * cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))) +
        Real.sqrt K * cexp (-I * (K : ℂ) * (φ₀ : ℂ)) * ∫ x in a..b, (g₁ x - g₁ a) *
          cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ)) by
      ext K; let E : ℝ → ℂ := fun x ↦ cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))
      have hE_cont : Continuous E := by fun_prop
      rw [show (fun x ↦ g₁ x * E x) = (fun x ↦ g₁ a * E x + (g₁ x - g₁ a) * E x) from
          funext fun x ↦ by ring,
        integral_add ((hE_cont.intervalIntegrable a b).const_mul _)
          (intervalIntegrable_Icc_sub_mul hab.le (g₁ a) hg₁_cont hE_cont.continuousOn)]; ring]
  simpa only [mul_assoc, add_zero] using hconst_lim.add hrem_lim

/-- **Quadratic stationary phase, Case 1 (`x₀ = a < b`), vanishing-boundary order `K^{-3/2}`**. -/
theorem tendsto_integral_quadPhase_left_vanishing {a b φ₀ ω : ℝ} (hab : a < b) (hω : 0 < ω)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 3 f (Icc a b)) (hfa : f a = 0)
    (hf'a : derivWithin f (Icc a b) a = 0) (hfb : f b = 0) :
    Tendsto
      (fun K : ℝ ↦ ((K ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (K : ℂ) * (φ₀ : ℂ)) *
        ∫ x in a..b, f x * Complex.exp (Complex.I * (K : ℂ) *
          ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ)))
      atTop
      (𝓝 (((Real.sqrt (2 * Real.pi) / (4 * ω ^ (3 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (3 * Complex.I * Real.pi / 4) *
        derivWithin (derivWithin f (Icc a b)) (Icc a b) a)) := by
  let f' := derivWithin f (Icc a b); let f'' := derivWithin f' (Icc a b)
  let g₁ := quadVanishG1 a f f' f''
  obtain ⟨M₂, M₃, _, hM₃, hf_bd, hg₁_bd, hg₁'_bd, hg₁_cont, hg₁'_cont, hg₁_d⟩ :=
    quadVanishG1_props hab hf hfa hf'a
  have hg₁_lim : Tendsto (fun K : ℝ ↦ Real.sqrt K * cexp (-I * (K : ℂ) * (φ₀ : ℂ)) *
        ∫ x in a..b, g₁ x * cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / ω) * cexp (I * Real.pi / 4) *
        (f'' a / 2))) :=
    (show g₁ a = f'' a / 2 by simp [g₁, quadVanishG1]) ▸
      quadVanish_g1_tendsto (φ₀ := φ₀) hab hω hM₃ hg₁_cont hg₁'_cont hg₁_d hg₁_bd hg₁'_bd
  have hpref : ((I / (ω : ℂ)) * ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / ω) *
        cexp (I * Real.pi / 4) * (f'' a / 2))) =
      ((Real.sqrt (2 * Real.pi) / (4 * ω ^ (3 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (3 * I * Real.pi / 4) * f'' a := by
    have hexp_mul : I * cexp (I * Real.pi / 4) = cexp (3 * I * Real.pi / 4) := by
      have hI : I = cexp (I * Real.pi / 2) := by
        rw [show I * Real.pi / 2 = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
      nth_rw 1 [hI]; rw [← Complex.exp_add]; congr 1; ring
    have hω_pow : ω * Real.sqrt ω = ω ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; nth_rw 1 [← Real.rpow_one ω]; rw [← Real.rpow_add hω]; norm_num
    rw [Real.sqrt_div (by positivity), ← hω_pow]; push_cast; rw [← hexp_mul]; ring
  have hprod := (tendsto_const_nhds (x := I / (ω : ℂ))).mul hg₁_lim
  rw [hpref] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  have hK32 : (K ^ (3 / 2 : ℝ) : ℝ) = K * Real.sqrt K := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hK,
      Real.rpow_one]
  rw [quadVanish_ibp_eq hab hω hK hf.continuousOn (hf.differentiableOn (by norm_num)) hfb hf_bd
    hg₁_cont hg₁_bd, hK32]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hK.ne']; rfl

/-- Reflection `x ↦ f (a + b - x)` preserves `ContDiffOn ℝ n _ (Icc a b)`. -/
lemma contDiffOn_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {n : ℕ} {f : ℝ → E} (hf : ContDiffOn ℝ n f (Icc a b)) :
    ContDiffOn ℝ n (fun x ↦ f (a + b - x)) (Icc a b) :=
  hf.comp (contDiff_const.sub contDiff_id).contDiffOn fun _ hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- First and second `derivWithin` of `x ↦ f (a + b - x)` at `a` match `-f'(b)` and `f''(b)`. -/
lemma derivWithin_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    derivWithin (fun x ↦ f (a + b - x)) (Icc a b) a = -derivWithin f (Icc a b) b ∧
    derivWithin (derivWithin (fun x ↦ f (a + b - x)) (Icc a b)) (Icc a b) a =
      derivWithin (derivWithin f (Icc a b)) (Icc a b) b := by
  let g : ℝ → E := fun x ↦ f (a + b - x)
  have hf_diff := hf.differentiableOn (by norm_num)
  have hf'_diff := (contDiffOn_derivWithin_Icc hab hf).differentiableOn one_ne_zero
  have hmap : MapsTo (fun t : ℝ ↦ a + b - t) (Icc a b) (Icc a b) := fun _ ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlin (x : ℝ) : HasDerivWithinAt (fun t : ℝ ↦ a + b - t) (-1) (Icc a b) x :=
    ((hasDerivWithinAt_id x (Icc a b)).const_sub (a + b)).congr_deriv (by simp)
  have hg'_eq (x : ℝ) (hx : x ∈ Icc a b) :
      derivWithin g (Icc a b) x = -derivWithin f (Icc a b) (a + b - x) := by
    simpa [g, Function.comp_def, neg_smul, one_smul] using
      ((hf_diff (a + b - x) (hmap hx)).hasDerivWithinAt.scomp x (hlin x) hmap).derivWithin
        (uniqueDiffOn_Icc hab x hx)
  refine ⟨by simpa using hg'_eq a (left_mem_Icc.mpr hab.le), ?_⟩
  have hcomp := ((hf'_diff (a + b - a) (hmap (left_mem_Icc.mpr hab.le))).hasDerivWithinAt.scomp a
    (hlin a) hmap).neg.congr (fun t ht ↦ hg'_eq t ht) (hg'_eq a (left_mem_Icc.mpr hab.le))
  simpa only [g, neg_smul, one_smul, neg_neg, add_sub_cancel_left] using
    hcomp.derivWithin (uniqueDiffOn_Icc hab a (left_mem_Icc.mpr hab.le))

private lemma integral_reflect_quad {a b φ₀ ω K : ℝ} (f : ℝ → ℂ) :
    (∫ x in a..b, f x * cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - b) ^ 2 : ℝ) : ℂ))) =
      ∫ x in a..b, f (a + b - x) * cexp (I * (K : ℂ) *
        ((φ₀ + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ)) := by
  have h := integral_comp_sub_left
    (fun t : ℝ ↦ f t * cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (t - b) ^ 2 : ℝ) : ℂ)))
    (a + b) (a := a) (b := b)
  rw [add_sub_cancel_right, add_sub_cancel_left] at h; rw [← h]
  refine integral_congr fun x _ ↦ ?_; congr 4; ring

/-- **Quadratic stationary phase, Case 3 (`x₀ = b > a`), quantitative `O(K⁻¹)` error bound**. -/
theorem norm_integral_quadPhase_right_sub_le {a b φ₀ ω : ℝ} (hab : a < b) (hω : 0 < ω)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, 0 < K →
      ‖(∫ x in a..b, f x * Complex.exp (Complex.I * (K : ℂ) *
            ((φ₀ + ω / 2 * (x - b) ^ 2 : ℝ) : ℂ))) -
          Complex.exp (Complex.I * (K : ℂ) * (φ₀ : ℂ)) *
            ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) *
              Complex.exp (Complex.I * Real.pi / 4) * f b)‖ ≤ C * (1 / K + 1 / K ^ 2) := by
  simp_rw [integral_reflect_quad (a := a) (b := b) (φ₀ := φ₀) (ω := ω) f]
  simpa only [add_sub_cancel_left] using
    norm_integral_quadPhase_left_sub_le (φ₀ := φ₀) hab hω (contDiffOn_reflect hf)

/-- **Quadratic stationary phase, Case 3 (`x₀ = b > a`), leading order `K^{-1/2}`**. -/
theorem tendsto_integral_quadPhase_right {a b φ₀ ω : ℝ} (hab : a < b) (hω : 0 < ω)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    Tendsto (fun K : ℝ ↦ Real.sqrt K * Complex.exp (-Complex.I * (K : ℂ) * (φ₀ : ℂ)) *
        ∫ x in a..b, f x * Complex.exp (Complex.I * (K : ℂ) *
          ((φ₀ + ω / 2 * (x - b) ^ 2 : ℝ) : ℂ))) atTop
      (𝓝 ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / ω) * Complex.exp (Complex.I * Real.pi / 4) *
        f b)) := by
  simp_rw [integral_reflect_quad (a := a) (b := b) (φ₀ := φ₀) (ω := ω) f]
  simpa only [add_sub_cancel_left] using
    tendsto_integral_quadPhase_left (φ₀ := φ₀) hab hω (contDiffOn_reflect hf)

/-- **Quadratic stationary phase, Case 3 (`x₀ = b > a`), vanishing-boundary order `K^{-3/2}`**. -/
theorem tendsto_integral_quadPhase_right_vanishing {a b φ₀ ω : ℝ} (hab : a < b) (hω : 0 < ω)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 3 f (Icc a b)) (hfb : f b = 0)
    (hf'b : derivWithin f (Icc a b) b = 0) (hfa : f a = 0) :
    Tendsto
      (fun K : ℝ ↦ ((K ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (K : ℂ) * (φ₀ : ℂ)) *
        ∫ x in a..b, f x * Complex.exp (Complex.I * (K : ℂ) *
          ((φ₀ + ω / 2 * (x - b) ^ 2 : ℝ) : ℂ)))
      atTop
      (𝓝 (((Real.sqrt (2 * Real.pi) / (4 * ω ^ (3 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (3 * Complex.I * Real.pi / 4) *
        derivWithin (derivWithin f (Icc a b)) (Icc a b) b)) := by
  have ⟨hd1, hd2⟩ := derivWithin_reflect hab (hf.of_le (by norm_num))
  have h := tendsto_integral_quadPhase_left_vanishing (φ₀ := φ₀) hab hω (contDiffOn_reflect hf)
    (by simpa using hfb) (by simp [hd1, hf'b]) (by simpa using hfa)
  simp_rw [integral_reflect_quad (a := a) (b := b) (φ₀ := φ₀) (ω := ω) f]; simpa [hd2] using h

/-- **Quadratic stationary phase, Case 2 (`a < x₀ < b`), quantitative `O(K⁻¹)` error bound**. -/
theorem norm_integral_quadPhase_interior_sub_le {a b x₀ φ₀ ω : ℝ} (hax : a < x₀) (hxb : x₀ < b)
    (hω : 0 < ω) {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, 0 < K →
      ‖(∫ x in a..b, f x * Complex.exp (Complex.I * (K : ℂ) *
            ((φ₀ + ω / 2 * (x - x₀) ^ 2 : ℝ) : ℂ))) -
          Complex.exp (Complex.I * (K : ℂ) * (φ₀ : ℂ)) *
            (Real.sqrt (2 * Real.pi / (K * ω)) *
              Complex.exp (Complex.I * Real.pi / 4) * f x₀)‖ ≤ C * (1 / K + 1 / K ^ 2) := by
  obtain ⟨C₁, _, hbd1⟩ := norm_integral_quadPhase_right_sub_le (φ₀ := φ₀) hax hω
    (hf.mono (Icc_subset_Icc_right hxb.le))
  obtain ⟨C₂, _, hbd2⟩ := norm_integral_quadPhase_left_sub_le (φ₀ := φ₀) hxb hω
    (hf.mono (Icc_subset_Icc_left hax.le))
  refine ⟨C₁ + C₂, by positivity, fun K hK ↦ ?_⟩
  let E : ℝ → ℂ := fun x ↦ cexp (I * (K : ℂ) * ((φ₀ + ω / 2 * (x - x₀) ^ 2 : ℝ) : ℂ))
  have hsplit := integral_split_of_mem_Icc hax.le hxb.le
    (intervalIntegrable_Icc_mul (hax.trans hxb).le hf.continuousOn
      (by fun_prop : Continuous E).continuousOn)
  have hlead_sum : cexp (I * (K : ℂ) * (φ₀ : ℂ)) *
        (Real.sqrt (2 * Real.pi / (K * ω)) * cexp (I * Real.pi / 4) * f x₀) =
      cexp (I * (K : ℂ) * (φ₀ : ℂ)) * ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) *
        cexp (I * Real.pi / 4) * f x₀) +
      cexp (I * (K : ℂ) * (φ₀ : ℂ)) * ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) *
        cexp (I * Real.pi / 4) * f x₀) := by ring
  change ‖(∫ x in a..b, f x * E x) - _‖ ≤ _; rw [← hsplit, hlead_sum]
  calc ‖((∫ x in a..x₀, f x * E x) + (∫ x in x₀..b, f x * E x)) - (_ + _)‖
      = ‖((∫ x in a..x₀, f x * E x) - _) + ((∫ x in x₀..b, f x * E x) - _)‖ := by congr 1; ring
    _ ≤ ‖(∫ x in a..x₀, f x * E x) - _‖ + ‖(∫ x in x₀..b, f x * E x) - _‖ := norm_add_le _ _
    _ ≤ C₁ * (1 / K + 1 / K ^ 2) + C₂ * (1 / K + 1 / K ^ 2) := add_le_add (hbd1 K hK) (hbd2 K hK)
    _ = (C₁ + C₂) * (1 / K + 1 / K ^ 2) := by ring

/-- **Quadratic stationary phase, Case 2 (`a < x₀ < b`), leading order `K^{-1/2}`**. -/
theorem tendsto_integral_quadPhase_interior {a b x₀ φ₀ ω : ℝ} (hax : a < x₀) (hxb : x₀ < b)
    (hω : 0 < ω) {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    Tendsto (fun K : ℝ ↦ Real.sqrt K * Complex.exp (-Complex.I * (K : ℂ) * (φ₀ : ℂ)) *
        ∫ x in a..b, f x * Complex.exp (Complex.I * (K : ℂ) *
          ((φ₀ + ω / 2 * (x - x₀) ^ 2 : ℝ) : ℂ))) atTop
      (𝓝 (Real.sqrt (2 * Real.pi / ω) * Complex.exp (Complex.I * Real.pi / 4) * f x₀)) := by
  obtain ⟨C, hC, hbd⟩ := norm_integral_quadPhase_interior_sub_le (φ₀ := φ₀) hax hxb hω hf
  simpa only [mul_assoc] using tendsto_sqrt_mul_exp_of_norm_sub_le (φ₀ := φ₀) hω
    (L := cexp (I * Real.pi / 4) * f x₀)
    ⟨C, hC, fun K hK ↦ by simpa only [mul_assoc] using hbd K hK⟩

end Papers.arxiv_2601_00406
