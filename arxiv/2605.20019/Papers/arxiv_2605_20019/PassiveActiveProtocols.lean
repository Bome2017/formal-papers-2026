module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Marta Reboiro, "Bounded
   Dyson maps and cavity-driven transitions in a time-dependent non-Hermitian spin-boson model",
   arXiv:2605.20019 (v2), https://arxiv.org/abs/2605.20019v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20019.Defs
public import Papers.arxiv_2605_20019.SqueezeDilation
public import Papers.arxiv_2605_20019.NonSqueezeSpectrum
public import Papers.arxiv_2605_20019.PerturbationTheory
public import Papers.arxiv_2605_20019.TransitionDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Passive vs. Active Cavity Protocols (§6.3)

Formalizes Section 6.3 of `MovingBoundRev.tex` and Figure `Trans02.pdf` under standard Lean
axioms: endpoint vanishing and derivative of the closed squeezing protocol
$\kappa(t) = \kappa_0 \sin^2(\pi t / T)$, vanishing final transition probability for the passive
protocol vs. nonzero intermediate frame mixing $\langle \psi_2^+ | S_\kappa | \psi_0^+ \rangle$,
exact Gaussian squeezing matrix elements, and the active resonant drive evaluation with
quantitative `Trans02.pdf` contrast witness.
-/

public section

namespace Papers.arxiv_2605_20019

open MeasureTheory
open scoped InnerProductSpace TensorProduct Topology

/-! ## Part A: §6.3 Passive vs. Active Protocols (`MovingBoundRev.tex:753-816`) -/

section PassiveAndActiveProtocols

/-- Closed squeezing-frame protocol vanishes at `t = 0`. -/
@[simp] theorem passiveProtocolKappa_zero (κ₀ T : ℝ) :
    passiveProtocolKappa κ₀ T 0 = 0 := by
  rw [passiveProtocolKappa_apply, mul_zero, zero_div, Real.sin_zero]; norm_num

/-- Closed squeezing-frame protocol vanishes at `t = T` whenever `T ≠ 0`. -/
@[simp] theorem passiveProtocolKappa_end (κ₀ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    passiveProtocolKappa κ₀ T T = 0 := by
  rw [passiveProtocolKappa_apply, mul_div_cancel_right₀ _ hT, Real.sin_pi]; norm_num

/-- Time derivative of `passiveProtocolKappa κ₀ T` is `passiveProtocolKappaDeriv κ₀ T`. -/
theorem hasDerivAt_passiveProtocolKappa (κ₀ T t : ℝ) :
    HasDerivAt (passiveProtocolKappa κ₀ T) (passiveProtocolKappaDeriv κ₀ T t) t := by
  have hin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / T) (Real.pi / T) t := by
    simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const T
  rw [passiveProtocolKappa_def]
  refine ((((Real.hasDerivAt_sin (Real.pi * t / T)).comp t hin).fun_pow 2).const_mul
    κ₀).congr_deriv ?_
  rw [passiveProtocolKappaDeriv_apply, show 2 * Real.pi * t / T = 2 * (Real.pi * t / T) by ring,
    Real.sin_two_mul]
  norm_num; ring

private lemma hasDerivAt_norm_sq_inner {ψ : ℝ → SpinHalfBoson} {ψ' : SpinHalfBoson} {t : ℝ}
    (x : SpinHalfBoson) (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s ↦ ‖⟪x, ψ s⟫_ℂ‖ ^ 2) (2 * (star ⟪x, ψ t⟫_ℂ * ⟪x, ψ'⟫_ℂ).re) t := by
  have hi : HasDerivAt (fun s ↦ ⟪x, ψ s⟫_ℂ) ⟪x, ψ'⟫_ℂ t :=
    ((hasDerivAt_const t x).inner ℂ hψ).congr_deriv (by simp only [inner_zero_left, add_zero])
  let hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hi
  let hj := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hi
  exact ((hr.fun_mul hr).fun_add (hj.fun_mul hj)).congr_of_eventuallyEq (.of_forall fun _ ↦ by
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.sq_norm,
      Complex.normSq_apply]) |>.congr_deriv (by
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring)

private lemma nonSqueeze_sector_orthogonal_const (af ab : ℝ → ℝ) (g : ℝ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (φ : ℝ → SpinHalfBoson) (hφ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ hdom : φ t ∈
      (nonSqueezeHamiltonianOp (af t) (ab t) (g t)).domain, HasDerivAt φ
        (-Complex.I • nonSqueezeHamiltonianOp (af t) (ab t) (g t) ⟨φ t, hdom⟩) t)
    (m : ℕ) (h0 : ⟪ketDown m, φ 0⟫_ℂ = 0 ∧ ⟪ketUp (m + 1), φ 0⟫_ℂ = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ⟪ketDown m, φ t⟫_ℂ = 0 ∧ ⟪ketUp (m + 1), φ t⟫_ℂ = 0 := by
  let u s := ⟪ketDown m, φ s⟫_ℂ; let v s := ⟪ketUp (m + 1), φ s⟫_ℂ
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      HasDerivAt (fun s ↦ ‖u s‖ ^ 2 + ‖v s‖ ^ 2) 0 t := by
    obtain ⟨hdom, hder⟩ := hφ t ht; set c2 : ℂ := g t * (Real.sqrt ((m : ℝ) + 1) : ℂ)
    have hD' : ⟪ketDown m, nonSqueezeHamiltonianOp (af t) (ab t) (g t) ⟨φ t, hdom⟩⟫_ℂ =
        ((ab t * m - af t / 2 : ℝ) : ℂ) * u t + star c2 * v t := by
      rw [← (isSelfAdjoint_nonSqueezeHamiltonianOp _ _ _).isFormalAdjoint
        ⟨_, ketDown_mem_nonSqueezeHamiltonianOp_domain _ _ _ m⟩ ⟨_, hdom⟩,
        nonSqueezeHamiltonianOp_ketDown, nonSqueezeHamHalf_ketDownSchwartz]
      simp only [c2, u, v, Complex.star_def, map_add, map_sub, map_smul, map_mul, map_div₀,
        Complex.conj_ofReal, Complex.conj_natCast, Complex.conj_ofNat,
        sbToSpinHalfBoson_ketDownSchwartz, sbToSpinHalfBoson_ketUpSchwartz, inner_add_left,
        inner_smul_left]
      push_cast; ring
    have hU' : ⟪ketUp (m + 1), nonSqueezeHamiltonianOp (af t) (ab t) (g t) ⟨φ t, hdom⟩⟫_ℂ =
        c2 * u t + ((ab t * ((m : ℝ) + 1) + af t / 2 : ℝ) : ℂ) * v t := by
      rw [← (isSelfAdjoint_nonSqueezeHamiltonianOp _ _ _).isFormalAdjoint
        ⟨_, ketUp_mem_nonSqueezeHamiltonianOp_domain _ _ _ (m + 1)⟩ ⟨_, hdom⟩,
        nonSqueezeHamiltonianOp_ketUp, nonSqueezeHamHalf_ketUpSchwartz_succ]
      simp only [c2, u, v, Complex.star_def, map_add, map_smul, map_mul, map_div₀, map_one,
        Complex.conj_ofReal, Complex.conj_natCast, Complex.conj_ofNat,
        sbToSpinHalfBoson_ketDownSchwartz, sbToSpinHalfBoson_ketUpSchwartz, inner_add_left,
        inner_smul_left, starRingEnd_self_apply]
      push_cast; ring
    refine ((hasDerivAt_norm_sq_inner (ketDown m) hder).fun_add
      (hasDerivAt_norm_sq_inner (ketUp (m + 1)) hder)).congr_deriv ?_
    change 2 * (star (u t) * _).re + 2 * (star (v t) * _).re = 0
    simp only [inner_smul_right, hD', hU', Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.I_re, Complex.neg_im, Complex.I_im, Complex.add_im, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  intro t ht
  have hle := (Convex.norm_image_sub_le_of_norm_deriv_le (fun s hs ↦ (hderiv s hs).differentiableAt)
    (fun s hs ↦ by rw [(hderiv s hs).deriv, norm_zero]) (convex_Icc 0 T) (Set.left_mem_Icc.mpr hT)
    ht).trans_eq (zero_mul _)
  rw [norm_le_zero_iff, sub_eq_zero] at hle
  simp only [u, v] at hle
  have hz := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (hle.trans (by simp only [h0.1, h0.2, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]))
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hz.1), norm_eq_zero.mp (sq_eq_zero_iff.mp hz.2)⟩

/-- **Vanishing Final Transition Probability for the Closed Passive Squeezing Protocol**
(`MovingBoundRev.tex:755-769, 793-795`): for any trajectory $\varphi$ generated by $h_0(t)$
starting in $|\psi_0^+\rangle$, $\psi(t) = S_{\kappa(t)} \varphi(t)$ with
$\kappa(t) = \kappa_0 \sin^2(\pi t / T)$ ($T > 0$) has zero final projection onto
$|\psi_2^\tau\rangle$
and all $m \neq 0$ sectors at $t = T$. -/
theorem closed_passive_protocol_final_zero (af ab : ℝ → ℝ) (g : ℝ → ℂ) (κ₀ : ℝ) {T : ℝ}
    (hT : 0 < T) (af0 ab0 : ℝ) (g0 : ℂ) (φ : ℝ → SpinHalfBoson)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ hdom : φ t ∈
      (nonSqueezeHamiltonianOp (af t) (ab t) (g t)).domain, HasDerivAt φ
        (-Complex.I • nonSqueezeHamiltonianOp (af t) (ab t) (g t) ⟨φ t, hdom⟩) t)
    (hinit : φ 0 = dressedKet 0 true af0 ab0 g0) :
    let ψ : ℝ → SpinHalfBoson := fun t ↦ spinHalfBosonSqueeze (passiveProtocolKappa κ₀ T t) (φ t)
    (∀ m : ℕ, m ≠ 0 → ⟪ketDown m, ψ T⟫_ℂ = 0 ∧ ⟪ketUp (m + 1), ψ T⟫_ℂ = 0) ∧
    (∀ m : ℕ, m ≠ 0 → ∀ (τ : Bool) (afT abT : ℝ) (gT : ℂ),
      ⟪dressedKet m τ afT abT gT, ψ T⟫_ℂ = 0) ∧
    (∀ (τ : Bool) (afT abT : ℝ) (gT : ℂ), ⟪dressedKet 2 τ afT abT gT, ψ T⟫_ℂ = 0) := by
  intro ψ
  have hψT : ψ T = φ T := by
    simp only [ψ, passiveProtocolKappa_end κ₀ hT.ne', spinHalfBosonSqueeze_zero_apply]
  have h0 : ∀ m : ℕ, m ≠ 0 → ⟪ketDown m, φ 0⟫_ℂ = 0 ∧ ⟪ketUp (m + 1), φ 0⟫_ℂ = 0 := fun m hm ↦ by
    simp only [hinit, dressedKet_true, inner_add_right, inner_smul_right, inner_ketDown_ketDown,
      inner_ketUp_ketUp, inner_ketDown_ketUp, inner_ketUp_ketDown, ite_eq_right hm,
      ite_eq_right (by omega : m + 1 ≠ 1), mul_zero, add_zero, zero_add, and_self]
  have hsec := fun m hm ↦ nonSqueeze_sector_orthogonal_const af ab g hT.le φ hφ m (h0 m hm) T
    (Set.right_mem_Icc.mpr hT.le)
  have hdressed : ∀ m : ℕ, m ≠ 0 → ∀ (τ : Bool) (afT abT : ℝ) (gT : ℂ),
      ⟪dressedKet m τ afT abT gT, ψ T⟫_ℂ = 0 := fun m hm τ afT abT gT ↦ by
    obtain ⟨hD, hU⟩ := hsec m hm; rw [hψT]
    cases τ <;> simp only [dressedKet_false, dressedKet_true, inner_add_left, inner_smul_left, hD,
      hU, mul_zero, add_zero]
  exact ⟨fun m hm ↦ by rw [hψT]; exact hsec m hm, hdressed,
    fun τ afT abT gT ↦ hdressed 2 (by norm_num) τ afT abT gT⟩

/-! ### Gaussian Matrix Elements of $S_\kappa$ and Intermediate Frame Mixing -/

private lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) := by
  have hint := integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
    (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  have h1 : IntegrableOn (fun x : ℝ ↦ |x| ^ (k : ℝ) * Real.exp (-b * x ^ 2)) (Set.Ici 0) :=
    hint.integrableOn.congr_fun (fun x (hx : 0 ≤ x) ↦ by rw [abs_of_nonneg hx]) measurableSet_Ici
  have h2 : IntegrableOn (fun x : ℝ ↦ |x| ^ (k : ℝ) * Real.exp (-b * x ^ 2)) (Set.Iic 0) :=
    hint.comp_neg.integrableOn.congr_fun (fun x (hx : x ≤ 0) ↦ by
      dsimp only; rw [abs_of_nonpos hx, neg_sq]) measurableSet_Iic
  have habs : Integrable (fun x : ℝ ↦ |x| ^ (k : ℝ) * Real.exp (-b * x ^ 2)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]; exact h2.union h1
  refine habs.mono' ((continuous_pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), Real.rpow_natCast]

private lemma tendsto_pow_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Filter.Tendsto (fun R : ℝ ↦ R ^ m * Real.exp (-b * R ^ 2)) Filter.atTop (𝓝 0) := by
  have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (m : ℝ)
  have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
  simpa using (ho.tendsto_div_nhds_zero.mul hexp).congr'
    (Filter.eventually_atTop.mpr ⟨1, fun x _ ↦ by
      rw [div_mul_cancel₀ _ (Real.exp_pos _).ne', Real.rpow_natCast, neg_mul]⟩)

private lemma integral_pow_add_two_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    (2 * b) * (∫ x : ℝ, x ^ (k + 2) * Real.exp (-b * x ^ 2)) =
      ((k : ℝ) + 1) * (∫ x : ℝ, x ^ k * Real.exp (-b * x ^ 2)) := by
  have hk := integrable_pow_mul_exp_neg_mul_sq hb k
  have hk2 := integrable_pow_mul_exp_neg_mul_sq hb (k + 2)
  let F : ℝ → ℝ := fun x ↦ x ^ (k + 1) * Real.exp (-b * x ^ 2)
  let f : ℝ → ℝ := fun x ↦ ((k : ℝ) + 1) * (x ^ k * Real.exp (-b * x ^ 2)) -
    (2 * b) * (x ^ (k + 2) * Real.exp (-b * x ^ 2))
  have hf_int : Integrable f := (hk.const_mul _).sub (hk2.const_mul _)
  have hderiv (x : ℝ) : HasDerivAt F (f x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
      simpa using hasDerivAt_pow (k + 1) x
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-b * y ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x :=
      (((hasDerivAt_pow 2 x).const_mul (-b)).congr_deriv (by ring)).exp
    refine (h1.mul h2).congr_deriv ?_; simp only [f, Nat.cast_add, Nat.cast_one]; ring
  have hzero : ∫ x : ℝ, f x = 0 := tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hf_int Filter.tendsto_neg_atTop_atBot Filter.tendsto_id)
    (((tendsto_pow_mul_exp_neg_mul_sq_atTop hb (k + 1)).sub (by
      have h0 := (tendsto_pow_mul_exp_neg_mul_sq_atTop hb (k + 1)).const_mul ((-1 : ℝ) ^ (k + 1))
      rw [mul_zero] at h0
      refine h0.congr fun R ↦ ?_
      dsimp only [F]; rw [neg_sq, show (-R) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * R ^ (k + 1) by
        rw [← mul_pow, neg_one_mul]]; ring)).congr'
      (Filter.Eventually.of_forall fun R ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hderiv x) hf_int.intervalIntegrable).symm) |>.trans (by simp))
  have hsplit : ∫ x : ℝ, f x = ((k : ℝ) + 1) * (∫ x : ℝ, x ^ k * Real.exp (-b * x ^ 2)) -
      (2 * b) * (∫ x : ℝ, x ^ (k + 2) * Real.exp (-b * x ^ 2)) := by
    dsimp only [f]
    rw [integral_sub (hk.const_mul _) (hk2.const_mul _), integral_const_mul, integral_const_mul]
  linarith only [hzero, hsplit]

private lemma integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  have h := integral_pow_add_two_mul_exp_neg_mul_sq hb 0
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, integral_gaussian] at h
  rw [mul_comm] at h
  exact (eq_div_of_mul_eq (mul_ne_zero two_ne_zero hb.ne') h).trans (by ring)

private lemma integral_pow_four_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) = (3 / (4 * b ^ 2)) * Real.sqrt (Real.pi / b) := by
  have h := integral_pow_add_two_mul_exp_neg_mul_sq hb 2
  rw [integral_sq_mul_exp_neg_mul_sq hb, show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, mul_comm] at h
  exact (eq_div_of_mul_eq (mul_ne_zero two_ne_zero hb.ne') h).trans (by ring)

private lemma qmp_const_mul {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ ↦ c * x) volume volume := by
  refine ⟨(measurable_const_mul c).aemeasurable, ?_⟩
  have hmap := Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hc
  simp only [smul_eq_mul] at hmap; rw [hmap]
  exact (Measure.AbsolutelyContinuous.refl _).smul_left _

private lemma inner_hermiteFunctionLp_bosonSqueezeLp_eq_integral (m n : ℕ) (κ : ℝ)
    (hint : Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction m x *
      (Real.exp (-κ / 2) * TauCeti.hermiteFunction n (Real.exp (-κ) * x)))) :
    ⟪TauCeti.hermiteFunctionLp ℂ m, bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n)⟫_ℂ =
      ((∫ x : ℝ, TauCeti.hermiteFunction m x *
          (Real.exp (-κ / 2) * TauCeti.hermiteFunction n (Real.exp (-κ) * x)) : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hae : (fun x : ℝ ↦ ⟪TauCeti.hermiteFunctionLp ℂ m x,
        (bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ n)) x⟫_ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ((TauCeti.hermiteFunction m x *
        (Real.exp (-κ / 2) * TauCeti.hermiteFunction n (Real.exp (-κ) * x)) : ℝ) : ℂ) := by
    have hcomp := (qmp_const_mul (Real.exp_pos (-κ)).ne').ae_eq_comp
      (TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n)
    filter_upwards [TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) m,
      coeFn_bosonSqueezeLp_ae κ (TauCeti.hermiteFunctionLp ℂ n), hcomp] with x hm hsq hn
    simp only [Function.comp_apply] at hn; rw [hm, hsq, hn]
    simp only [RCLike.inner_apply, Complex.coe_algebraMap, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [integral_congr_ae hae]
  exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint

private lemma cosh_sinh_squeeze_ids (κ : ℝ) :
    (1 + Real.exp (-κ) ^ 2) / 2 = Real.exp (-κ) * Real.cosh κ ∧
      1 - (1 + Real.exp (-κ) ^ 2) / 2 = Real.exp (-κ) * Real.sinh κ ∧
      Real.exp (-κ / 2) = Real.sqrt (Real.exp (-κ)) := by
  have hmul : Real.exp (-κ) * Real.exp κ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul2 : Real.exp (-κ) * Real.exp (-κ) = Real.exp (-κ) ^ 2 := (sq _).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.cosh_eq, mul_div_assoc', mul_add, hmul, hmul2]
  · rw [Real.sinh_eq, mul_div_assoc', mul_sub, hmul, hmul2]; ring
  · rw [show Real.exp (-κ) = Real.exp (-κ / 2) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos _).le]

/-- Exact squeezing matrix element `⟪ψ_2, S_κ ψ_0⟫ = sinh κ / (√2 (cosh κ)^(3/2))`. -/
theorem inner_hermiteFunctionLp_bosonSqueezeLp_two_zero (κ : ℝ) :
    ⟪TauCeti.hermiteFunctionLp ℂ 2, bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ =
      ((Real.sinh κ / (Real.sqrt 2 * Real.cosh κ ^ (3 / 2 : ℝ)) : ℝ) : ℂ) := by
  set a : ℝ := Real.exp (-κ); set b : ℝ := (1 + a ^ 2) / 2
  have ha_pos : 0 < a := Real.exp_pos _; have hb_pos : 0 < b := by dsimp [b]; positivity
  obtain ⟨hb_cosh, h1mb, hrt_a⟩ := cosh_sinh_squeeze_ids κ
  change b = a * Real.cosh κ at hb_cosh; change 1 - b = a * Real.sinh κ at h1mb
  have hpt (x : ℝ) : TauCeti.hermiteFunction 2 x *
        (Real.exp (-κ / 2) * TauCeti.hermiteFunction 0 (Real.exp (-κ) * x)) =
      (Real.sqrt a / (Real.sqrt 2 * Real.sqrt Real.pi)) *
        (2 * (x ^ 2 * Real.exp (-b * x ^ 2)) - Real.exp (-b * x ^ 2)) := by
    rw [TauCeti.hermiteFunction_two, TauCeti.hermiteFunction_zero, hrt_a]
    have hexp : Real.exp (-(x ^ 2 / 2)) * Real.exp (-((a * x) ^ 2 / 2)) =
        Real.exp (-b * x ^ 2) := by rw [← Real.exp_add]; congr 1; dsimp [b]; ring
    have hrt2pi : Real.sqrt (2 * Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi) =
        Real.sqrt 2 * Real.sqrt Real.pi := by
      rw [Real.sqrt_mul (by norm_num), mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
    have h1 : (x * Real.sqrt 2) ^ 2 - 1 = 2 * x ^ 2 - 1 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    calc _ = (((x * Real.sqrt 2) ^ 2 - 1) * Real.sqrt a /
          (Real.sqrt (2 * Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi))) *
          (Real.exp (-(x ^ 2 / 2)) * Real.exp (-((a * x) ^ 2 / 2))) := by dsimp [a]; ring
      _ = _ := by rw [hrt2pi, h1, hexp]; ring
  have h0 := integrable_exp_neg_mul_sq hb_pos; have h2 := integrable_pow_mul_exp_neg_mul_sq hb_pos 2
  rw [inner_hermiteFunctionLp_bosonSqueezeLp_eq_integral 2 0 κ
    (by simp_rw [hpt]; exact ((h2.const_mul 2).sub h0).const_mul _)]
  congr 1; simp_rw [hpt]
  rw [integral_const_mul, integral_sub (h2.const_mul 2) h0, integral_const_mul,
    integral_sq_mul_exp_neg_mul_sq hb_pos, integral_gaussian, Real.sqrt_div Real.pi_pos.le b,
    show Real.cosh κ ^ (3 / 2 : ℝ) = Real.cosh κ * Real.sqrt (Real.cosh κ) by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (Real.cosh_pos κ), Real.rpow_one,
        Real.sqrt_eq_rpow]]
  have hb_sqrt : Real.sqrt b = Real.sqrt a * Real.sqrt (Real.cosh κ) := by
    rw [hb_cosh, Real.sqrt_mul ha_pos.le]
  have hmain : (Real.sqrt a / (Real.sqrt 2 * Real.sqrt Real.pi)) *
      (2 * (1 / (2 * b) * (Real.sqrt Real.pi / Real.sqrt b)) - Real.sqrt Real.pi / Real.sqrt b) =
      (Real.sqrt a * (1 - b)) / (Real.sqrt 2 * b * Real.sqrt b) := by
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hb_pos.ne', (Real.sqrt_pos.mpr hb_pos).ne',
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  rw [hmain, h1mb, hb_sqrt, hb_cosh]
  field_simp [ha_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne',
    (Real.sqrt_pos.mpr (Real.cosh_pos κ)).ne', (Real.cosh_pos κ).ne',
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

/-- Exact squeezing matrix element `⟪ψ_3, S_κ ψ_1⟫ = √(3/2) * sinh κ / (cosh κ)^(5/2)`. -/
theorem inner_hermiteFunctionLp_bosonSqueezeLp_three_one (κ : ℝ) :
    ⟪TauCeti.hermiteFunctionLp ℂ 3, bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ 1)⟫_ℂ =
      ((Real.sqrt (3 / 2) * Real.sinh κ / Real.cosh κ ^ (5 / 2 : ℝ) : ℝ) : ℂ) := by
  set a : ℝ := Real.exp (-κ); set b : ℝ := (1 + a ^ 2) / 2
  have ha_pos : 0 < a := Real.exp_pos _; have hb_pos : 0 < b := by dsimp [b]; positivity
  obtain ⟨hb_cosh, h1mb, hrt_a⟩ := cosh_sinh_squeeze_ids κ
  change b = a * Real.cosh κ at hb_cosh; change 1 - b = a * Real.sinh κ at h1mb
  have hr32_eq : Real.sqrt (3 / 2) = Real.sqrt 3 / Real.sqrt 2 := Real.sqrt_div (by norm_num) 2
  have h3 (x : ℝ) : TauCeti.hermiteFunction 3 x =
      (2 * x ^ 3 - 3 * x) * Real.exp (-(x ^ 2 / 2)) /
        (Real.sqrt 3 * Real.sqrt (Real.sqrt Real.pi)) := by
    have hm := TauCeti.mul_hermiteFunction 2 x
    push_cast at hm
    rw [show (2 + 1 : ℝ) / 2 = 3 / 2 by norm_num, div_self two_ne_zero, Real.sqrt_one,
      one_mul] at hm
    change x * TauCeti.hermiteFunction 2 x =
      Real.sqrt (3 / 2) * TauCeti.hermiteFunction 3 x + TauCeti.hermiteFunction 1 x at hm
    rw [hr32_eq] at hm
    have hval : TauCeti.hermiteFunction 3 x =
        (x * TauCeti.hermiteFunction 2 x - TauCeti.hermiteFunction 1 x) /
          (Real.sqrt 3 / Real.sqrt 2) := by
      rw [eq_div_iff (by positivity : Real.sqrt 3 / Real.sqrt 2 ≠ 0)]; linarith only [hm]
    rw [hval, TauCeti.hermiteFunction_two, TauCeti.hermiteFunction_one_eq,
      Real.sqrt_mul (by norm_num), show (x * Real.sqrt 2) ^ 2 - 1 = 2 * x ^ 2 - 1 by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring]
    field_simp [(by positivity : Real.sqrt 2 ≠ 0), (by positivity : Real.sqrt 3 ≠ 0),
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne']
    rw [show Real.sqrt 2 ^ 2 = 2 by exact Real.sq_sqrt (by norm_num)]; ring
  have hpt (x : ℝ) : TauCeti.hermiteFunction 3 x *
        (Real.exp (-κ / 2) * TauCeti.hermiteFunction 1 (Real.exp (-κ) * x)) =
      (Real.sqrt 2 * a * Real.sqrt a / (Real.sqrt 3 * Real.sqrt Real.pi)) *
        (2 * (x ^ 4 * Real.exp (-b * x ^ 2)) - 3 * (x ^ 2 * Real.exp (-b * x ^ 2))) := by
    rw [h3, TauCeti.hermiteFunction_one_eq, hrt_a]
    have hexp : Real.exp (-(x ^ 2 / 2)) * Real.exp (-((a * x) ^ 2 / 2)) =
        Real.exp (-b * x ^ 2) := by rw [← Real.exp_add]; congr 1; dsimp [b]; ring
    have hrpi2 : Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi) =
        Real.sqrt Real.pi := Real.mul_self_sqrt (Real.sqrt_nonneg _)
    calc _ = ((2 * x ^ 3 - 3 * x) * (Real.sqrt 2 * (a * x) * Real.sqrt a) /
          (Real.sqrt 3 * (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi)))) *
          (Real.exp (-(x ^ 2 / 2)) * Real.exp (-((a * x) ^ 2 / 2))) := by dsimp [a]; ring
      _ = _ := by rw [hrpi2, hexp]; ring
  have h2 := integrable_pow_mul_exp_neg_mul_sq hb_pos 2
  have h4 := integrable_pow_mul_exp_neg_mul_sq hb_pos 4
  rw [inner_hermiteFunctionLp_bosonSqueezeLp_eq_integral 3 1 κ
    (by simp_rw [hpt]; exact ((h4.const_mul 2).sub (h2.const_mul 3)).const_mul _)]
  congr 1; simp_rw [hpt]
  rw [integral_const_mul, integral_sub (h4.const_mul 2) (h2.const_mul 3), integral_const_mul,
    integral_const_mul, integral_pow_four_mul_exp_neg_mul_sq hb_pos,
    integral_sq_mul_exp_neg_mul_sq hb_pos, Real.sqrt_div Real.pi_pos.le b,
    show Real.cosh κ ^ (5 / 2 : ℝ) = Real.cosh κ ^ 2 * Real.sqrt (Real.cosh κ) by
      rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (Real.cosh_pos κ),
        Real.rpow_natCast, Real.sqrt_eq_rpow], hr32_eq]
  have hb_sqrt : Real.sqrt b = Real.sqrt a * Real.sqrt (Real.cosh κ) := by
    rw [hb_cosh, Real.sqrt_mul ha_pos.le]
  have hmain : (Real.sqrt 2 * a * Real.sqrt a / (Real.sqrt 3 * Real.sqrt Real.pi)) *
      (2 * (3 / (4 * b ^ 2) * (Real.sqrt Real.pi / Real.sqrt b)) -
        3 * (1 / (2 * b) * (Real.sqrt Real.pi / Real.sqrt b))) =
      (Real.sqrt 3 / Real.sqrt 2) * (a * Real.sqrt a * (1 - b)) / (b ^ 2 * Real.sqrt b) := by
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hb_pos.ne', (Real.sqrt_pos.mpr hb_pos).ne',
      (by positivity : Real.sqrt 2 ≠ 0), (by positivity : Real.sqrt 3 ≠ 0)]
    rw [show Real.sqrt 2 ^ 2 = 2 by exact Real.sq_sqrt (by norm_num),
      show Real.sqrt 3 ^ 2 = 3 by exact Real.sq_sqrt (by norm_num)]; ring
  rw [hmain, h1mb, hb_sqrt, hb_cosh]
  field_simp [ha_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne',
    (Real.sqrt_pos.mpr (Real.cosh_pos κ)).ne', (Real.cosh_pos κ).ne',
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

/-- Exact squeezing overlap `⟨ψ_2^+ | S_κ | ψ_0^+⟩` between dressed eigenstates (`Trans02.pdf`). -/
theorem inner_dressedKet_two_spinHalfBosonSqueeze_zero_eq (κ af ab : ℝ) (g : ℂ) :
    ⟪dressedKet 2 true af ab g, spinHalfBosonSqueeze κ (dressedKet 0 true af ab g)⟫_ℂ =
      ((Real.cos (mixingAngle 2 af ab g) * Real.cos (mixingAngle 0 af ab g) *
          (Real.sinh κ / (Real.sqrt 2 * Real.cosh κ ^ (3 / 2 : ℝ))) +
        Real.sin (mixingAngle 2 af ab g) * Real.sin (mixingAngle 0 af ab g) *
          (Real.sqrt (3 / 2) * Real.sinh κ / Real.cosh κ ^ (5 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hD : spinHalfBosonSqueeze κ (ketDown 0) =
      spinHalfTensorEquiv (spinDown ⊗ₜ[ℂ] bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ 0)) := by
    rw [← spinHalfTensorEquiv_spinDown_hermite 0, spinHalfBosonSqueeze_tensor]
  have hU : spinHalfBosonSqueeze κ (ketUp (0 + 1)) =
      spinHalfTensorEquiv (spinUp ⊗ₜ[ℂ] bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ 1)) := by
    rw [← spinHalfTensorEquiv_spinUp_hermite 1, spinHalfBosonSqueeze_tensor]
  have hDD : ⟪ketDown 2, spinHalfBosonSqueeze κ (ketDown 0)⟫_ℂ =
      ⟪TauCeti.hermiteFunctionLp ℂ 2, bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ 0)⟫_ℂ := by
    rw [hD, ← spinHalfTensorEquiv_spinDown_hermite 2, spinHalfTensorEquiv.inner_map_map,
      TensorProduct.inner_tmul, inner_spinDown_spinDown, one_mul]
  have hUU : ⟪ketUp (2 + 1), spinHalfBosonSqueeze κ (ketUp (0 + 1))⟫_ℂ =
      ⟪TauCeti.hermiteFunctionLp ℂ 3, bosonSqueezeLp κ (TauCeti.hermiteFunctionLp ℂ 1)⟫_ℂ := by
    rw [hU, ← spinHalfTensorEquiv_spinUp_hermite 3, spinHalfTensorEquiv.inner_map_map,
      TensorProduct.inner_tmul, inner_spinUp_spinUp, one_mul]
  have hDU : ⟪ketDown 2, spinHalfBosonSqueeze κ (ketUp (0 + 1))⟫_ℂ = 0 := by
    rw [hU, ← spinHalfTensorEquiv_spinDown_hermite 2, spinHalfTensorEquiv.inner_map_map,
      TensorProduct.inner_tmul, inner_spinDown_spinUp, zero_mul]
  have hUD : ⟪ketUp (2 + 1), spinHalfBosonSqueeze κ (ketDown 0)⟫_ℂ = 0 := by
    rw [hD, ← spinHalfTensorEquiv_spinUp_hermite 3, spinHalfTensorEquiv.inner_map_map,
      TensorProduct.inner_tmul, inner_spinUp_spinDown, zero_mul]
  rw [dressedKet_true, dressedKet_true, map_add, map_smul, map_smul, inner_add_left,
    inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    hDD, hDU, hUD, hUU, inner_hermiteFunctionLp_bosonSqueezeLp_two_zero,
    inner_hermiteFunctionLp_bosonSqueezeLp_three_one]
  simp only [Complex.conj_ofReal, map_mul, mul_zero, add_zero, zero_add]
  have hph : starRingEnd ℂ (phaseFactor g) * phaseFactor g = 1 := star_phaseFactor_mul g
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination (Real.sin (mixingAngle 2 af ab g) : ℂ) *
    (Real.sin (mixingAngle 0 af ab g) : ℂ) *
    ((Real.sqrt (3 / 2) * Real.sinh κ / Real.cosh κ ^ (5 / 2 : ℝ) : ℝ) : ℂ) * hph

/-- **Nonzero Intermediate Squeezing Frame Mixing (`Trans02.pdf`)**: whenever `κ > 0`, the
fixed-frame overlap `⟪ψ_2^+, S_κ ψ_0^+⟫` has strictly positive real part and squared modulus. -/
theorem inner_dressedKet_two_spinHalfBosonSqueeze_zero_pos {κ : ℝ} (hκ : 0 < κ) (af ab : ℝ)
    (g : ℂ) :
    0 < (⟪dressedKet 2 true af ab g, spinHalfBosonSqueeze κ (dressedKet 0 true af ab g)⟫_ℂ).re ∧
    0 < ‖⟪dressedKet 2 true af ab g,
      spinHalfBosonSqueeze κ (dressedKet 0 true af ab g)⟫_ℂ‖ ^ 2 := by
  have hsh : 0 < Real.sinh κ := Real.sinh_pos_iff.mpr hκ
  have hch : 0 < Real.cosh κ := Real.cosh_pos κ
  have h1 : 0 < Real.sinh κ / (Real.sqrt 2 * Real.cosh κ ^ (3 / 2 : ℝ)) := by positivity
  have h2 : 0 < Real.sqrt (3 / 2) * Real.sinh κ / Real.cosh κ ^ (5 / 2 : ℝ) := by positivity
  have hval : 0 < Real.cos (mixingAngle 2 af ab g) * Real.cos (mixingAngle 0 af ab g) *
      (Real.sinh κ / (Real.sqrt 2 * Real.cosh κ ^ (3 / 2 : ℝ))) +
      Real.sin (mixingAngle 2 af ab g) * Real.sin (mixingAngle 0 af ab g) *
        (Real.sqrt (3 / 2) * Real.sinh κ / Real.cosh κ ^ (5 / 2 : ℝ)) := by
    by_cases hg : g = 0
    · subst hg
      have hθ : mixingAngle 2 af ab 0 = mixingAngle 0 af ab 0 := by
        simp only [mixingAngle_def, omegaGap_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]
      rw [hθ, ← sq, ← sq]
      rcases eq_or_lt_of_le (sq_nonneg (Real.cos (mixingAngle 0 af ab 0))) with hc0 | hcpos
      · have hs1 : Real.sin (mixingAngle 0 af ab 0) ^ 2 = 1 := by
          linarith only [Real.cos_sq_add_sin_sq (mixingAngle 0 af ab 0), hc0]
        rw [← hc0, hs1]; linarith only [h2]
      · exact add_pos_of_pos_of_nonneg (mul_pos hcpos h1) (mul_nonneg (sq_nonneg _) h2.le)
    · have hc0 : 0 < Real.cos (mixingAngle 0 af ab g) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith only [Real.pi_pos, mixingAngle_nonneg 0 af ab g],
         mixingAngle_lt_pi_div_two_of_ne_zero 0 af ab hg⟩
      have hc2 : 0 < Real.cos (mixingAngle 2 af ab g) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith only [Real.pi_pos, mixingAngle_nonneg 2 af ab g],
         mixingAngle_lt_pi_div_two_of_ne_zero 2 af ab hg⟩
      have hs0 : 0 < Real.sin (mixingAngle 0 af ab g) := Real.sin_pos_of_pos_of_lt_pi
        (mixingAngle_pos_of_ne_zero 0 af ab hg)
        (by linarith only [Real.pi_pos, mixingAngle_le_pi_div_two 0 af ab g])
      have hs2 : 0 < Real.sin (mixingAngle 2 af ab g) := Real.sin_pos_of_pos_of_lt_pi
        (mixingAngle_pos_of_ne_zero 2 af ab hg)
        (by linarith only [Real.pi_pos, mixingAngle_le_pi_div_two 2 af ab g])
      positivity
  rw [inner_dressedKet_two_spinHalfBosonSqueeze_zero_eq]
  refine ⟨by rw [Complex.ofReal_re]; exact hval, ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact sq_pos_of_pos hval

/-! ### Active Protocol Resonance and Quantitative `Trans02.pdf` Contrast -/

private lemma ofReal_sin_eq (x : ℝ) : (Real.sin x : ℂ) =
    (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ))) /
      (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin, div_eq_div_iff (by norm_num) (mul_ne_zero two_ne_zero
    Complex.I_ne_zero), show -(x : ℂ) * Complex.I = -Complex.I * (x : ℂ) by ring,
    show (x : ℂ) * Complex.I = Complex.I * (x : ℂ) by ring]
  calc (Complex.exp (-Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (x : ℂ))) * Complex.I *
        (2 * Complex.I)
      = 2 * (Complex.I * Complex.I) *
        (Complex.exp (-Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (x : ℂ))) := by ring
    _ = -2 * (Complex.exp (-Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (x : ℂ))) := by
        rw [Complex.I_mul_I]; ring
    _ = _ := by ring

private lemma ofReal_cos_eq (x : ℝ) : (Real.cos x : ℂ) =
    (Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ))) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, show (x : ℂ) * Complex.I = Complex.I * (x : ℂ) by ring,
    show -(x : ℂ) * Complex.I = -Complex.I * (x : ℂ) by ring]

private lemma intervalIntegral_exp_I_mul {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * ((c * T : ℝ) : ℂ)) - 1) / (Complex.I * (c : ℂ)) := by
  have hc' : Complex.I * (c : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc)
  have heq : (fun t : ℝ ↦ Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ Complex.exp ((Complex.I * (c : ℂ)) * (t : ℂ)) := by
    ext t; push_cast; ring_nf
  rw [heq, integral_exp_mul_complex hc']
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_mul, mul_assoc]

/-- Exact first-order resonance amplitude for the active drive $\chi(t) = \dot{\kappa}(t)$ at
$T = 2\pi / \Delta_n^{\tau\sigma}$ (`MovingBoundRev.tex:771-782`). -/
theorem constBgFirstOrderAmp_passiveKappaDeriv_res (n : ℕ) (τ σ : Bool) (af ab κ₀ : ℝ) (g : ℂ)
    {Δ : ℝ} (hΔ : Δ = energyGapTwo n τ σ af ab g) (hΔ0 : Δ ≠ 0) :
    let T := 2 * Real.pi / Δ
    constBgFirstOrderAmp n τ σ af ab g (passiveProtocolKappaDeriv κ₀ T) T =
      Complex.I * ((Real.pi * κ₀ * coeffB n τ σ af ab g / 4 : ℝ) : ℂ) := by
  intro T
  have h2piT : 2 * Real.pi / T = Δ := by dsimp [T]; field_simp [hΔ0, Real.pi_ne_zero]
  have hpiT : Real.pi / T = Δ / 2 := by dsimp [T]; field_simp [hΔ0, Real.pi_ne_zero]
  have hint : (fun t : ℝ ↦ (passiveProtocolKappaDeriv κ₀ T t : ℂ) *
        Complex.exp (Complex.I * ((energyGapTwo n τ σ af ab g * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ ((κ₀ * Δ / 4 : ℝ) : ℂ) / Complex.I *
        (Complex.exp (Complex.I * ((2 * Δ * t : ℝ) : ℂ)) - 1) := by
    ext t
    rw [passiveProtocolKappaDeriv_apply, show 2 * Real.pi * t / T = (2 * Real.pi / T) * t by ring,
      h2piT, hpiT, ← hΔ]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ofReal_sin_eq]; push_cast
    have hmul : Complex.exp (-Complex.I * ((Δ * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Δ * t : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * ((Δ * t : ℝ) : ℂ) +
        Complex.I * ((Δ * t : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
    have hsq : Complex.exp (Complex.I * ((Δ * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Δ * t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * Δ * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    push_cast at hmul hsq ⊢
    calc (κ₀ : ℂ) * ((Δ : ℂ) / 2) * ((Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ))) -
          Complex.exp (-Complex.I * ((Δ : ℂ) * (t : ℂ)))) / (2 * Complex.I)) *
          Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ)))
        = (κ₀ : ℂ) * (Δ : ℂ) / 4 / Complex.I * (Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ))) -
            Complex.exp (-Complex.I * ((Δ : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * ((Δ : ℂ) * (t : ℂ)))) := by ring
      _ = _ := by rw [hsq, hmul]
  have hI1 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((2 * Δ * t : ℝ) : ℂ))) volume 0 T :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 T
  rw [constBgFirstOrderAmp_apply, hint, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hI1 intervalIntegrable_const,
    intervalIntegral_exp_I_mul (mul_ne_zero two_ne_zero hΔ0) T, intervalIntegral.integral_const]
  have h4pi : Complex.exp (Complex.I * ((2 * Δ * T : ℝ) : ℂ)) = 1 := by
    rw [show 2 * Δ * T = 2 * (2 * Real.pi) by dsimp [T]; field_simp [hΔ0]]
    push_cast; rw [show Complex.I * (2 * (2 * (Real.pi : ℂ))) = (2 : ℤ) * (2 * Real.pi * Complex.I)
      by ring, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [h4pi, sub_self, zero_div, zero_sub, Complex.real_smul, sub_zero, mul_one,
    show ((κ₀ * Δ / 4 : ℝ) : ℂ) / Complex.I * -(T : ℂ) =
      Complex.I * ((κ₀ * Δ * T / 4 : ℝ) : ℂ) by
      push_cast; rw [div_eq_mul_inv, Complex.inv_I]; ring,
    show κ₀ * Δ * T / 4 = Real.pi * κ₀ / 2 by dsimp [T]; field_simp [hΔ0]; norm_num]
  push_cast; ring

/-- Exact first-order resonance probability for the active drive $\chi(t) = \dot{\kappa}(t)$ at
$T = 2\pi / \Delta_n^{\tau\sigma}$. -/
theorem constBgFirstOrderProb_passiveKappaDeriv_res (n : ℕ) (τ σ : Bool) (af ab κ₀ : ℝ) (g : ℂ)
    {Δ : ℝ} (hΔ : Δ = energyGapTwo n τ σ af ab g) (hΔ0 : Δ ≠ 0) :
    let T := 2 * Real.pi / Δ
    constBgFirstOrderProb n τ σ af ab g (passiveProtocolKappaDeriv κ₀ T) T =
      (Real.pi * κ₀ * coeffB n τ σ af ab g / 4) ^ 2 := by
  intro T
  rw [constBgFirstOrderProb_apply, constBgFirstOrderAmp_passiveKappaDeriv_res n τ σ af ab κ₀ g
    hΔ hΔ0, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Strict positivity of the resonant active-drive first-order transition probability. -/
theorem active_protocol_firstOrder_pos (n : ℕ) (af ab : ℝ) (g : ℂ) {κ₀ : ℝ} (hκ₀ : κ₀ ≠ 0)
    {Δ : ℝ} (hΔ : Δ = energyGapTwo n true true af ab g) (hΔ0 : Δ ≠ 0) :
    let T := 2 * Real.pi / Δ
    0 < constBgFirstOrderProb n true true af ab g (passiveProtocolKappaDeriv κ₀ T) T := by
  intro T
  rw [constBgFirstOrderProb_passiveKappaDeriv_res n true true af ab κ₀ g hΔ hΔ0]
  exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hκ₀)
    (coeffB_pos n af ab g).ne') (by norm_num))

/-- **Quantitative `Trans02.pdf` Parameters and Passive-vs.-Active Contrast**
(`MovingBoundRev.tex:784-801`): for $A_b = 1, A_f = 0.4, g = 0.25, \kappa_0 = 0.15$, verifies tight
bounds on $E_0^+, E_2^+, \Delta_0^{++}, T = 2\pi / \Delta_0^{++}$, stability $|\dot\kappa(t)| < 1$,
nonzero intermediate passive projection at $T / 2$, zero final passive projection at $T$, and
$P^{(1)}_{2,+\leftarrow 0,+}(T) > 0.07$ under the active drive. -/
theorem trans02_params_and_contrast :
    let af : ℝ := 0.4; let ab : ℝ := 1; let g : ℂ := (0.25 : ℝ); let κ₀ : ℝ := 0.15
    let Δ := energyGapPlusPlus 0 af ab g; let T := 2 * Real.pi / Δ
    let φ : ℝ → SpinHalfBoson := fun t ↦
      Complex.exp (-Complex.I * ((instEnergy 0 true af ab g * t : ℝ) : ℂ)) •
        dressedKet 0 true af ab g
    let ψ : ℝ → SpinHalfBoson := fun t ↦ spinHalfBosonSqueeze (passiveProtocolKappa κ₀ T t) (φ t)
    instEnergy 0 true af ab g ∈ Set.Ioo (1.243 : ℝ) 1.244 ∧
      instEnergy 2 true af ab g ∈ Set.Ioo (3.323 : ℝ) 3.324 ∧
      Δ ∈ Set.Ioo (2.079 : ℝ) 2.080 ∧ T ∈ Set.Ioo (3.020 : ℝ) 3.022 ∧
      (∀ t : ℝ, |passiveProtocolKappaDeriv κ₀ T t| < 1) ∧
      0 < ‖⟪dressedKet 2 true af ab g, ψ (T / 2)⟫_ℂ‖ ^ 2 ∧
      ⟪dressedKet 2 true af ab g, ψ T⟫_ℂ = 0 ∧
      0.07 < constBgFirstOrderProb 0 true true af ab g (passiveProtocolKappaDeriv κ₀ T) T := by
  intro af ab g κ₀ Δ T φ ψ
  have hg_norm : ‖g‖ = 0.25 := by
    change ‖((0.25 : ℝ) : ℂ)‖ = 0.25
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hΩ0_sq : omegaGap 0 af ab g ^ 2 = 2.21 := by rw [omegaGap_sq, hg_norm]; norm_num [af, ab]
  have hΩ2_sq : omegaGap 2 af ab g ^ 2 = 2.71 := by rw [omegaGap_sq, hg_norm]; norm_num [af, ab]
  have hΩ0_lo : 1.4866 < omegaGap 0 af ab g :=
    lt_of_pow_lt_pow_left₀ 2 (omegaGap_nonneg 0 af ab g) (by rw [hΩ0_sq]; norm_num)
  have hΩ0_hi : omegaGap 0 af ab g < 1.4867 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hΩ0_sq]; norm_num)
  have hΩ2_lo : 1.6462 < omegaGap 2 af ab g :=
    lt_of_pow_lt_pow_left₀ 2 (omegaGap_nonneg 2 af ab g) (by rw [hΩ2_sq]; norm_num)
  have hΩ2_hi : omegaGap 2 af ab g < 1.6463 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hΩ2_sq]; norm_num)
  have hE0 : instEnergy 0 true af ab g ∈ Set.Ioo (1.243 : ℝ) 1.244 := by
    rw [instEnergy_true]; exact ⟨by linarith only [hΩ0_lo], by linarith only [hΩ0_hi]⟩
  have hE2 : instEnergy 2 true af ab g ∈ Set.Ioo (3.323 : ℝ) 3.324 := by
    rw [instEnergy_true]; exact ⟨by linarith only [hΩ2_lo], by linarith only [hΩ2_hi]⟩
  have hΔ_lo : 2.07975 < Δ := by
    dsimp [Δ]; rw [energyGapPlusPlus_apply, instEnergy_true, instEnergy_true]
    linarith only [hΩ0_hi, hΩ2_lo]
  have hΔ_hi : Δ < 2.07985 := by
    dsimp [Δ]; rw [energyGapPlusPlus_apply, instEnergy_true, instEnergy_true]
    linarith only [hΩ0_lo, hΩ2_hi]
  have hΔ_pos : 0 < Δ := by linarith only [hΔ_lo]
  have hT_lo : 3.020 < T := by
    dsimp [T]; rw [lt_div_iff₀ hΔ_pos]; nlinarith only [Real.pi_gt_d4, hΔ_hi]
  have hT_hi : T < 3.022 := by
    dsimp [T]; rw [div_lt_iff₀ hΔ_pos]; nlinarith only [Real.pi_lt_d4, hΔ_lo]
  have hT_pos : 0 < T := by linarith only [hT_lo]
  have hstab : ∀ t : ℝ, |passiveProtocolKappaDeriv κ₀ T t| < 1 := fun t ↦ by
    rw [passiveProtocolKappaDeriv_apply, show Real.pi / T = Δ / 2 by
      dsimp [T]; field_simp [hΔ_pos.ne']]
    calc |κ₀ * (Δ / 2) * Real.sin (2 * Real.pi * t / T)|
        = |κ₀ * (Δ / 2)| * |Real.sin (2 * Real.pi * t / T)| := abs_mul _ _
      _ ≤ |κ₀ * (Δ / 2)| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ < 1 := by
        rw [mul_one, abs_of_pos (by dsimp [κ₀]; positivity)]
        dsimp [κ₀]; linarith only [hΔ_hi]
  have hmid : 0 < ‖⟪dressedKet 2 true af ab g, ψ (T / 2)⟫_ℂ‖ ^ 2 := by
    have hk_mid : passiveProtocolKappa κ₀ T (T / 2) = κ₀ := by
      rw [passiveProtocolKappa_apply, show Real.pi * (T / 2) / T = Real.pi / 2 by
        field_simp [hT_pos.ne'], Real.sin_pi_div_two]; norm_num
    have hinner : ⟪dressedKet 2 true af ab g, ψ (T / 2)⟫_ℂ =
        Complex.exp (-Complex.I * ((instEnergy 0 true af ab g * (T / 2) : ℝ) : ℂ)) *
          ⟪dressedKet 2 true af ab g, spinHalfBosonSqueeze κ₀ (dressedKet 0 true af ab g)⟫_ℂ := by
      dsimp [ψ, φ]; rw [hk_mid, map_smul, inner_smul_right]
    rw [hinner, norm_mul, mul_pow, show ‖Complex.exp (-Complex.I *
        ((instEnergy 0 true af ab g * (T / 2) : ℝ) : ℂ))‖ = 1 by
      rw [show -Complex.I * ((instEnergy 0 true af ab g * (T / 2) : ℝ) : ℂ) =
        ((-(instEnergy 0 true af ab g * (T / 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I], one_pow, one_mul]
    exact (inner_dressedKet_two_spinHalfBosonSqueeze_zero_pos (by norm_num : (0 : ℝ) < κ₀)
      af ab g).2
  have hend : ⟪dressedKet 2 true af ab g, ψ T⟫_ℂ = 0 := by
    have hbase : dressedKet 0 true af ab g ∈ (nonSqueezeHamiltonianOp af ab g).domain := by
      rw [← dressedHilbertBasis_some af ab g 0 true]
      exact dressedHilbertBasis_mem_domain af ab g (some (0, true))
    have heig := nonSqueezeHamiltonianOp_dressedHilbertBasis af ab g (some (0, true))
    simp only [dressedHilbertBasis_some] at heig
    have hφ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ hdom : φ t ∈
        (nonSqueezeHamiltonianOp af ab g).domain, HasDerivAt φ
          (-Complex.I • nonSqueezeHamiltonianOp af ab g ⟨φ t, hdom⟩) t := fun t _ ↦ by
      have hdom : φ t ∈ (nonSqueezeHamiltonianOp af ab g).domain :=
        (nonSqueezeHamiltonianOp af ab g).domain.smul_mem _ hbase
      refine ⟨hdom, ?_⟩
      have hsm := (nonSqueezeHamiltonianOp af ab g).map_smul
        (Complex.exp (-Complex.I * ((instEnergy 0 true af ab g * t : ℝ) : ℂ)))
        ⟨dressedKet 0 true af ab g, hbase⟩
      change nonSqueezeHamiltonianOp af ab g ⟨φ t, hdom⟩ = _ at hsm
      rw [hsm, heig, smul_smul, smul_smul]
      have harg : HasDerivAt (fun s : ℝ ↦ -Complex.I * ((instEnergy 0 true af ab g * s : ℝ) : ℂ))
          (-Complex.I * (instEnergy 0 true af ab g : ℂ)) t := by
        simpa [mul_comm, Complex.ofReal_mul] using
          ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul
            (instEnergy 0 true af ab g : ℂ)).const_mul (-Complex.I))
      exact (harg.cexp.smul_const (dressedKet 0 true af ab g)).congr_deriv (by congr 1; ring)
    exact (closed_passive_protocol_final_zero (fun _ ↦ af) (fun _ ↦ ab) (fun _ ↦ g) κ₀
      hT_pos af ab g φ hφ (by simp only [φ, mul_zero, Complex.ofReal_zero,
        Complex.exp_zero, one_smul])).2.2 true af ab g
  have hprob :
      0.07 < constBgFirstOrderProb 0 true true af ab g (passiveProtocolKappaDeriv κ₀ T) T := by
    rw [constBgFirstOrderProb_passiveKappaDeriv_res 0 true true af ab κ₀ g
      (energyGapTwo_true_true 0 af ab g).symm hΔ_pos.ne']
    have hg0 : g ≠ 0 := by dsimp [g]; norm_num
    have hsin_sq (k : ℕ) : Real.sin (mixingAngle k af ab g) ^ 2 =
        (1 + (ab + af) / omegaGap k af ab g) / 2 := by
      have h2 := cos_two_mul_mixingAngle k af ab g ((omegaGap_ne_zero_iff k af ab g).mpr (.inr hg0))
      rw [Real.cos_two_mul', neg_div] at h2
      rw [eq_div_iff two_ne_zero]
      linear_combination Real.sin_sq_add_cos_sq (mixingAngle k af ab g) - h2
    have hs0_sq : 0.97 < Real.sin (mixingAngle 0 af ab g) ^ 2 := by
      rw [hsin_sq, lt_div_iff₀ (by norm_num), show ab + af = 1.4 by norm_num [af, ab]]
      have hdiv : 1.4 / 1.487 < 1.4 / omegaGap 0 af ab g :=
        div_lt_div_of_pos_left (by norm_num) (lt_trans (by norm_num) hΩ0_lo)
          (lt_trans hΩ0_hi (by norm_num))
      linarith only [hdiv]
    have hs2_sq : 0.925 < Real.sin (mixingAngle 2 af ab g) ^ 2 := by
      rw [hsin_sq, lt_div_iff₀ (by norm_num), show ab + af = 1.4 by norm_num [af, ab]]
      have hdiv : 1.4 / 1.647 < 1.4 / omegaGap 2 af ab g :=
        div_lt_div_of_pos_left (by norm_num) (lt_trans (by norm_num) hΩ2_lo)
          (lt_trans hΩ2_hi (by norm_num))
      linarith only [hdiv]
    have hθ_pos (k : ℕ) : 0 < Real.sin (mixingAngle k af ab g) := Real.sin_pos_of_pos_of_lt_pi
      (mixingAngle_pos_of_ne_zero k af ab hg0)
      (lt_of_le_of_lt (mixingAngle_le_pi_div_two k af ab g) (div_lt_self Real.pi_pos (by norm_num)))
    have hc_pos (k : ℕ) : 0 < Real.cos (mixingAngle k af ab g) := Real.cos_pos_of_mem_Ioo
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr (div_pos Real.pi_pos (by norm_num)))
        (mixingAngle_nonneg k af ab g),
       mixingAngle_lt_pi_div_two_of_ne_zero k af ab hg0⟩
    have hss_sq : 0.94 ^ 2 < (Real.sin (mixingAngle 2 af ab g) *
        Real.sin (mixingAngle 0 af ab g)) ^ 2 := by
      rw [mul_pow]; nlinarith only [hs0_sq, hs2_sq]
    have hss : 0.94 < Real.sin (mixingAngle 2 af ab g) * Real.sin (mixingAngle 0 af ab g) :=
      lt_of_pow_lt_pow_left₀ 2 (mul_pos (hθ_pos 2) (hθ_pos 0)).le hss_sq
    have hr6 : 2.449 < Real.sqrt (((0 : ℝ) + 2) * ((0 : ℝ) + 3)) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hB_gt : 2.30 < coeffB 0 true true af ab g := by
      rw [coeffB_true_true]; simp only [Nat.cast_zero]
      change _ < Real.cos (mixingAngle 2 af ab g) * Real.cos (mixingAngle 0 af ab g) *
          Real.sqrt (((0 : ℝ) + 1) * ((0 : ℝ) + 2)) +
        Real.sin (mixingAngle 2 af ab g) * Real.sin (mixingAngle 0 af ab g) *
          Real.sqrt (((0 : ℝ) + 2) * ((0 : ℝ) + 3))
      have h1 : 0 < Real.cos (mixingAngle 2 af ab g) * Real.cos (mixingAngle 0 af ab g) *
          Real.sqrt (((0 : ℝ) + 1) * ((0 : ℝ) + 2)) :=
        mul_pos (mul_pos (hc_pos 2) (hc_pos 0)) (by positivity)
      have hprod : 0.94 * 2.449 < Real.sin (mixingAngle 2 af ab g) *
          Real.sin (mixingAngle 0 af ab g) * Real.sqrt (((0 : ℝ) + 2) * ((0 : ℝ) + 3)) := by
        nlinarith only [hss, hr6]
      exact lt_add_of_pos_of_lt h1 (lt_trans (by norm_num) hprod)
    have hamp : 0.27 < Real.pi * κ₀ * coeffB 0 true true af ab g / 4 := by
      have hpiB : 3.1415 * 2.30 < Real.pi * coeffB 0 true true af ab g := by
        nlinarith only [Real.pi_gt_d4, hB_gt]
      have h1 : (0.27 : ℝ) < (3.1415 * 2.30) * 0.15 / 4 := by norm_num
      have h2 : (3.1415 * 2.30) * 0.15 / 4 <
          (Real.pi * coeffB 0 true true af ab g) * 0.15 / 4 := by gcongr
      dsimp [κ₀]
      exact (h1.trans h2).trans_eq (by ring)
    nlinarith only [hamp]
  exact ⟨hE0, hE2, ⟨by linarith only [hΔ_lo], by linarith only [hΔ_hi]⟩, ⟨hT_lo, hT_hi⟩,
    hstab, hmid, hend, hprob⟩

end PassiveAndActiveProtocols

end Papers.arxiv_2605_20019
