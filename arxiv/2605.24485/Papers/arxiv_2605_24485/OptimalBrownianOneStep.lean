/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.OptimalBrownianStein

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# One-Step Uniform `O(h^{3/2})` Characteristic-Function Estimate

Proves the uniform one-step `O(h^{3/2})` characteristic-function error bound for the `h_λ`-weighted
Gaussian increment integral used to telescope the Girsanov characteristic function of `optBrownian`
under `optWienerMeasure`, using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:
* `exists_oneStep_charFun_bound`: uniform `O(h^{3/2})` one-step tilted characteristic-function
  bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory RealInnerProductSpace

/-! ### 2. One-Step Uniform `O(h^{3/2})` Characteristic-Function Estimate -/

section OneStepEstimate

variable {d : ℕ}

private lemma norm_euclideanSpace_single_one (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp only [EuclideanSpace.single, PiLp.norm_single, norm_one]

private lemma gaussianPi_abs_pow_integrable {h : ℝ≥0} (hh_pos : 0 < (h : ℝ)) (i : Fin d) (k : ℕ) :
    Integrable (fun w : Fin d → ℝ ↦ |w i| ^ k)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 h) := by
  have h1d : Integrable (fun x : ℝ ↦ |x| ^ k) (gaussianReal 0 h) := by
    have hh_ne : h ≠ 0 := fun h0 ↦ by simp [h0] at hh_pos
    rw [gaussianReal_of_var_ne_zero 0 hh_ne, integrable_withDensity_iff
      (measurable_gaussianPDF 0 h) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    refine (integrable_abs_pow_mul_gaussianPDFReal hh_pos k).congr (ae_of_all _ fun x ↦ ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 h x)]
  exact (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 h) i
    ).integrable_comp_of_integrable h1d

private lemma prefactor_error_bound {B M₁ C_fish β h Ξ₁ Ξ₂ E_c α c h1y : ℝ}
    (hh1_pos : 0 < h1y) (hh1_le : h1y ≤ B) (hc_nn : 0 ≤ c) (hc_eq : c = h * Ξ₂ / 2)
    (hexpc_le : Real.exp c ≤ E_c) (hα1 : |α| * h1y ≤ h * √(2 * β) * Ξ₁ * M₁)
    (hα2 : α ^ 2 * h1y ≤ (2 * β) * h ^ 2 * Ξ₁ ^ 2 * C_fish) :
    ‖(Complex.exp (-Complex.I * (α : ℂ) + (c : ℂ)) *
        (1 + Complex.I * (α : ℂ) - (c : ℂ)) - 1) * (h1y : ℂ)‖ ≤
      E_c * (β * Ξ₁ ^ 2 * C_fish + Ξ₂ ^ 2 / 2 * B + (Ξ₂ / 2) * √(2 * β) * Ξ₁ * M₁) * h ^ 2 := by
  have hB_nn : 0 ≤ B := hh1_pos.le.trans hh1_le
  have hEc_nn : 0 ≤ E_c := (Real.exp_pos c).le.trans hexpc_le
  have hsplit2 : Complex.exp (-Complex.I * (α : ℂ) + (c : ℂ)) *
        (1 + Complex.I * (α : ℂ) - (c : ℂ)) - 1 =
      Complex.exp (c : ℂ) * (Complex.exp (-Complex.I * (α : ℂ)) * (1 + Complex.I * (α : ℂ)) - 1) +
      (Complex.exp (c : ℂ) * (1 - (c : ℂ)) - 1) -
      (c : ℂ) * Complex.exp (c : ℂ) * (Complex.exp (-Complex.I * (α : ℂ)) - 1) := by
    rw [Complex.exp_add]; ring
  rw [hsplit2, sub_mul, add_mul]
  have hA : ‖Complex.exp (c : ℂ) *
      (Complex.exp (-Complex.I * (α : ℂ)) * (1 + Complex.I * (α : ℂ)) - 1) * (h1y : ℂ)‖ ≤
      E_c * (β * Ξ₁ ^ 2 * C_fish) * h ^ 2 := by
    have hrot : ‖Complex.exp (-Complex.I * (α : ℂ)) * (1 + Complex.I * (α : ℂ)) - 1‖ =
        ‖Complex.exp (Complex.I * (α : ℂ)) - (1 + Complex.I * (α : ℂ))‖ := by
      have h1 : Complex.exp (-Complex.I * (α : ℂ)) * (1 + Complex.I * (α : ℂ)) - 1 =
          -(Complex.exp (-Complex.I * (α : ℂ)) *
            (Complex.exp (Complex.I * (α : ℂ)) - (1 + Complex.I * (α : ℂ)))) := by
        rw [mul_sub, ← Complex.exp_add]; simp
      rw [h1, norm_neg, norm_mul, show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal, hrot, Complex.norm_real,
      Real.norm_of_nonneg hh1_pos.le]
    calc Real.exp c * ‖Complex.exp (Complex.I * (α : ℂ)) - (1 + Complex.I * (α : ℂ))‖ * h1y
        ≤ E_c * (α ^ 2 / 2) * h1y := by
          gcongr; exact norm_cexp_I_mul_sub_linear_le α
      _ = E_c * (α ^ 2 * h1y) / 2 := by ring
      _ ≤ E_c * ((2 * β) * h ^ 2 * Ξ₁ ^ 2 * C_fish) / 2 := by gcongr
      _ = E_c * (β * Ξ₁ ^ 2 * C_fish) * h ^ 2 := by ring
  have hB : ‖(Complex.exp (c : ℂ) * (1 - (c : ℂ)) - 1) * (h1y : ℂ)‖ ≤
      E_c * (Ξ₂ ^ 2 / 2 * B) * h ^ 2 := by
    have hreal : Complex.exp (c : ℂ) * (1 - (c : ℂ)) - 1 =
        ((Real.exp c * (1 - c) - 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]; push_cast; ring
    rw [norm_mul, hreal, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hh1_pos.le]
    calc |Real.exp c * (1 - c) - 1| * h1y
        ≤ (2 * c ^ 2 * Real.exp c) * B := mul_le_mul (abs_exp_mul_one_sub_sub_one_le hc_nn)
          hh1_le hh1_pos.le (by positivity)
      _ ≤ (2 * c ^ 2 * E_c) * B := by gcongr
      _ = E_c * (Ξ₂ ^ 2 / 2 * B) * h ^ 2 := by rw [hc_eq]; ring
  have hC : ‖(c : ℂ) * Complex.exp (c : ℂ) * (Complex.exp (-Complex.I * (α : ℂ)) - 1) *
      (h1y : ℂ)‖ ≤ E_c * ((Ξ₂ / 2) * √(2 * β) * Ξ₁ * M₁) * h ^ 2 := by
    have hrot : ‖Complex.exp (-Complex.I * (α : ℂ)) - 1‖ ≤ |α| := by
      rw [show -Complex.I * (α : ℂ) = Complex.I * ((-α : ℝ) : ℂ) by push_cast; ring]
      simpa using norm_cexp_I_mul_sub_one_le (-α)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nn,
      Complex.norm_exp_ofReal, Complex.norm_real, Real.norm_of_nonneg hh1_pos.le]
    calc c * Real.exp c * ‖Complex.exp (-Complex.I * (α : ℂ)) - 1‖ * h1y
        ≤ c * E_c * |α| * h1y := by gcongr
      _ = c * E_c * (|α| * h1y) := by ring
      _ ≤ c * E_c * (h * √(2 * β) * Ξ₁ * M₁) := by gcongr
      _ = E_c * ((Ξ₂ / 2) * √(2 * β) * Ξ₁ * M₁) * h ^ 2 := by rw [hc_eq]; ring
  calc ‖_ + _ - _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ E_c * (β * Ξ₁ ^ 2 * C_fish) * h ^ 2 + E_c * (Ξ₂ ^ 2 / 2 * B) * h ^ 2 +
        E_c * ((Ξ₂ / 2) * √(2 * β) * Ξ₁ * M₁) * h ^ 2 := by linarith
    _ = E_c * (β * Ξ₁ ^ 2 * C_fish + Ξ₂ ^ 2 / 2 * B +
        (Ξ₂ / 2) * √(2 * β) * Ξ₁ * M₁) * h ^ 2 := by ring

private lemma oneStep_moment_identities {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam B M₁ M₂ C_fish : ℝ} {t₀ T₀ t r₁ r₂ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : (t₀ : ℝ) + (t : ℝ) < (T₀ : ℝ)) (hr₁₂ : r₁ < r₂) (hr₂t : r₂ ≤ t)
    (hbd : ∀ s ≤ (t₀ : ℝ) + (t : ℝ), ∀ z : EuclideanSpace ℝ (Fin d),
      hLambda f (T₀ : ℝ) β lam s z ≤ B ∧
      ‖fderiv ℝ (hLambda f (T₀ : ℝ) β lam s) z‖ ≤ M₁ ∧
      ‖fderiv ℝ (fderiv ℝ (hLambda f (T₀ : ℝ) β lam s)) z‖ ≤ M₂ ∧
      ‖fderiv ℝ (hLambda f (T₀ : ℝ) β lam s) z‖ ^ 2 /
        hLambda f (T₀ : ℝ) β lam s z ≤ C_fish)
    (y : EuclideanSpace ℝ (Fin d)) :
    let h : ℝ≥0 := r₂ - r₁
    let μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 h
    let g := hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₂ : ℝ))
    let h₁ := hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))
    let L : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      √(2 * β) • (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap
    let G : (Fin d → ℝ) → ℝ := fun w ↦ g (y + L w)
    (∫ w, G w ∂μ = h₁ y) ∧
    (∀ i : Fin d, ∫ w, w i * G w ∂μ =
      (h : ℝ) * √(2 * β) * fderiv ℝ h₁ y (EuclideanSpace.single i 1)) ∧
    (∀ i j : Fin d, ∫ w, w i * w j * G w ∂μ =
      (if i = j then (h : ℝ) * h₁ y else 0) +
      (2 * β) * (h : ℝ) ^ 2 * ∫ w,
        fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
          (EuclideanSpace.single i 1) ∂μ) := by
  intro h μ g h₁ L G
  have hh_pos : 0 < (h : ℝ) := by
    dsimp only [h]; rw [NNReal.coe_sub hr₁₂.le]; exact sub_pos.2 (NNReal.coe_lt_coe.2 hr₁₂)
  have hr₂_le : (t₀ : ℝ) + (r₂ : ℝ) ≤ (t₀ : ℝ) + (t : ℝ) := by
    linarith [NNReal.coe_le_coe.2 hr₂t]
  have hr₂_lt_T : (t₀ : ℝ) + (r₂ : ℝ) < (T₀ : ℝ) := hr₂_le.trans_lt ht
  have hr₁_lt_r₂ : (t₀ : ℝ) + (r₁ : ℝ) < (t₀ : ℝ) + (r₂ : ℝ) := by
    linarith [NNReal.coe_lt_coe.2 hr₁₂]
  have hg_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    contDiff_hLambda_space hf hT hβ hlam hr₂_lt_T
  have hL_apply : ∀ w : Fin d → ℝ, L w = √(2 * β) • WithLp.toLp 2 w := fun _ ↦ rfl
  have hL_single : ∀ i : Fin d, L (Pi.single i 1) = √(2 * β) • EuclideanSpace.single i 1 :=
    fun i ↦ by ext j; simp [L, EuclideanSpace.single]
  have hsem : ∀ z : EuclideanSpace ℝ (Fin d),
      h₁ z = ∫ w : Fin d → ℝ, g (z + L w) ∂μ := fun z ↦ by
    have h0 := integral_hLambdaClosed_gaussianPi hf hT hβ hlam hr₁_lt_r₂ hr₂_lt_T.le z
    have hto : Real.toNNReal (((t₀ : ℝ) + (r₂ : ℝ)) - ((t₀ : ℝ) + (r₁ : ℝ))) = h := by
      ext; rw [Real.coe_toNNReal _ (sub_nonneg.2 hr₁_lt_r₂.le)]
      dsimp only [h]; rw [NNReal.coe_sub hr₁₂.le]; ring
    rw [hto] at h0
    simpa [g, h₁, μ, hL_apply, hLambdaClosed_eq_of_lt f hr₂_lt_T] using h0.symm
  have hfd_sem : ∀ v : EuclideanSpace ℝ (Fin d),
      fderiv ℝ h₁ y v = ∫ w : Fin d → ℝ, fderiv ℝ g (y + L w) v ∂μ := fun v ↦ by
    have hhas := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z (w : Fin d → ℝ) ↦ g (z + L w))
      (F' := fun z (w : Fin d → ℝ) ↦ fderiv ℝ g (z + L w))
      (μ := μ) (s := univ) (x₀ := y) (bound := fun _ ↦ M₁)
      univ_mem
      (Eventually.of_forall fun z ↦
        (hg_cd.continuous.comp (continuous_const.add L.continuous)).aestronglyMeasurable)
      ((integrable_const B).mono'
        (hg_cd.continuous.comp (continuous_const.add L.continuous)).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (hLambda_pos hf hT hβ hlam hr₂_lt_T _).le]
          exact (hbd _ hr₂_le _).1))
      (((hg_cd.fderiv_right (m := 0) (by simp)).continuous.comp
        (continuous_const.add L.continuous)).aestronglyMeasurable)
      (ae_of_all _ fun w z _ ↦ (hbd _ hr₂_le _).2.1)
      (integrable_const M₁)
      (ae_of_all _ fun w z _ ↦ by
        have := (hg_cd.differentiable (by simp) _).hasFDerivAt.comp z
          ((hasFDerivAt_id z).add_const (L w))
        simpa [Function.comp_def] using this)
    have hfd_eq : fderiv ℝ h₁ y = ∫ w : Fin d → ℝ, fderiv ℝ g (y + L w) ∂μ := by
      rw [funext hsem]; exact hhas.fderiv
    rw [hfd_eq]
    have hint_fd : Integrable (fun w : Fin d → ℝ ↦ fderiv ℝ g (y + L w)) μ :=
      (integrable_const M₁).mono'
        (((hg_cd.fderiv_right (m := 0) (by simp)).continuous.comp
          (continuous_const.add L.continuous)).aestronglyMeasurable)
        (ae_of_all _ fun w ↦ (hbd _ hr₂_le _).2.1)
    exact (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint_fd |>.symm
  have hG_cd : ContDiff ℝ 2 G :=
    (hg_cd.of_le (by simp)).comp (contDiff_const.add L.contDiff)
  have hG_fd : ∀ w, fderiv ℝ G w = (fderiv ℝ g (y + L w)).comp L := fun w ↦ by
    have h1 := (hg_cd.differentiable (by simp) (y + L w)).hasFDerivAt.comp w
      (L.hasFDerivAt.const_add y)
    exact h1.fderiv
  have hG_fd2 : ∀ w i j, fderiv ℝ (fun u ↦ fderiv ℝ G u (Pi.single i 1)) w (Pi.single j 1) =
      (2 * β) * fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) := fun w i j ↦ by
    have hfun : (fun u ↦ fderiv ℝ G u (Pi.single i 1)) =
        fun u ↦ fderiv ℝ g (y + L u) (L (Pi.single i 1)) := funext fun u ↦ by
      rw [hG_fd u]; rfl
    rw [hfun]
    have hd1 : HasFDerivAt (fun u ↦ fderiv ℝ g (y + L u))
        ((fderiv ℝ (fderiv ℝ g) (y + L w)).comp L) w :=
      ((hg_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
        (y + L w)).hasFDerivAt.comp w (L.hasFDerivAt.const_add y)
    have hd2 := hd1.clm_apply (hasFDerivAt_const (L (Pi.single i 1)) w)
    rw [hd2.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add, hL_single, map_smul,
      smul_apply, smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
  set MG := max B (max (M₁ * ‖L‖) (M₂ * ‖L‖ ^ 2))
  have hMG0 : ∀ w, |G w| ≤ MG := fun w ↦ by
    rw [abs_of_pos (hLambda_pos hf hT hβ hlam hr₂_lt_T _)]
    exact (hbd _ hr₂_le _).1.trans (le_max_left _ _)
  have hMG1 : ∀ w, ‖fderiv ℝ G w‖ ≤ MG := fun w ↦ by
    rw [hG_fd w]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hbd _ hr₂_le _).2.1 (norm_nonneg L))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hMG2 : ∀ w, ‖fderiv ℝ (fderiv ℝ G) w‖ ≤ MG := fun w ↦ by
    have hfd2 : fderiv ℝ (fderiv ℝ G) w =
        ((ContinuousLinearMap.compL ℝ (Fin d → ℝ) (EuclideanSpace ℝ (Fin d)) ℝ).flip L).comp
          ((fderiv ℝ (fderiv ℝ g) (y + L w)).comp L) := by
      have hfun : fderiv ℝ G = fun u ↦
          (ContinuousLinearMap.compL ℝ (Fin d → ℝ) (EuclideanSpace ℝ (Fin d)) ℝ).flip L
            (fderiv ℝ g (y + L u)) := funext fun u ↦ by rw [hG_fd u]; rfl
      rw [hfun]
      have hd1 : HasFDerivAt (fun u ↦ fderiv ℝ g (y + L u))
          ((fderiv ℝ (fderiv ℝ g) (y + L w)).comp L) w :=
        ((hg_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
          (y + L w)).hasFDerivAt.comp w (L.hasFDerivAt.const_add y)
      exact (((ContinuousLinearMap.compL ℝ (Fin d → ℝ) (EuclideanSpace ℝ (Fin d)) ℝ).flip
        L).hasFDerivAt.comp w hd1).fderiv
    rw [hfd2]
    calc ‖((ContinuousLinearMap.compL ℝ (Fin d → ℝ) (EuclideanSpace ℝ (Fin d)) ℝ).flip L).comp
            ((fderiv ℝ (fderiv ℝ g) (y + L w)).comp L)‖
        ≤ ‖(ContinuousLinearMap.compL ℝ (Fin d → ℝ) (EuclideanSpace ℝ (Fin d)) ℝ).flip L‖ *
            ‖(fderiv ℝ (fderiv ℝ g) (y + L w)).comp L‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L‖ * (‖fderiv ℝ (fderiv ℝ g) (y + L w)‖ * ‖L‖) := by
          refine mul_le_mul ?_ (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) (norm_nonneg _)
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun T ↦ ?_
          simpa [mul_comm] using ContinuousLinearMap.opNorm_comp_le T L
      _ ≤ ‖L‖ * (M₂ * ‖L‖) := by gcongr; exact (hbd _ hr₂_le _).2.2.1
      _ = M₂ * ‖L‖ ^ 2 := by ring
      _ ≤ MG := (le_max_right _ _).trans (le_max_right _ _)
  have hM0 : ∫ w, G w ∂μ = h₁ y := (hsem y).symm
  refine ⟨hM0, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [integral_coord_mul_gaussianPi_eq hh_pos (hG_cd.of_le (by norm_num)) hMG0 hMG1 i]
    have hrew : ∀ w : Fin d → ℝ,
        fderiv ℝ G w (Pi.single i 1) =
          √(2 * β) * fderiv ℝ g (y + L w) (EuclideanSpace.single i 1) :=
      fun w ↦ by
        rw [hG_fd w, ContinuousLinearMap.comp_apply, hL_single i, map_smul, smul_eq_mul]
    simp_rw [hrew, integral_const_mul]
    rw [hfd_sem (EuclideanSpace.single i 1)]
    dsimp only [μ]; ring
  · rw [integral_coord_mul_coord_mul_gaussianPi_eq hh_pos hG_cd hMG0 hMG1 hMG2 i j, hM0]
    simp_rw [hG_fd2, integral_const_mul]; ring

private lemma oneStep_drift_bounds {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam M₁ C_fish : ℝ} {t₀ T₀ r₁ : ℝ≥0} {h : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (hr₁_lt_T : (t₀ : ℝ) + (r₁ : ℝ) < (T₀ : ℝ)) (hh_pos : 0 < (h : ℝ))
    (y : EuclideanSpace ℝ (Fin d)) (ξ : Fin d → ℝ)
    (hM1 : ‖fderiv ℝ (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))) y‖ ≤ M₁)
    (hCf : ‖fderiv ℝ (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))) y‖ ^ 2 /
      hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ)) y ≤ C_fish) :
    let h₁ := hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))
    let α : ℝ := ((h : ℝ) / √(2 * β)) *
      ∑ i : Fin d, ξ i * optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ)) y i
    let Ξ₁ : ℝ := ∑ i : Fin d, |ξ i|
    (α * h₁ y = (h : ℝ) * √(2 * β) *
      ∑ i : Fin d, ξ i * fderiv ℝ h₁ y (EuclideanSpace.single i 1)) ∧
    (|α| * h₁ y ≤ (h : ℝ) * √(2 * β) * Ξ₁ * M₁) ∧
    (α ^ 2 * h₁ y ≤ (2 * β) * (h : ℝ) ^ 2 * Ξ₁ ^ 2 * C_fish) := by
  intro h₁ α Ξ₁
  have hh₁_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h₁ :=
    contDiff_hLambda_space hf hT hβ hlam hr₁_lt_T
  have hh₁_pos : 0 < h₁ y := hLambda_pos hf hT hβ hlam hr₁_lt_T y
  have hsqrt_pos : 0 < √(2 * β) := Real.sqrt_pos.2 (by positivity)
  have hα_h1 : α * h₁ y = (h : ℝ) * √(2 * β) *
      ∑ i : Fin d, ξ i * fderiv ℝ h₁ y (EuclideanSpace.single i 1) := by
    have hdrift : ∀ i : Fin d,
        optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ)) y i * h₁ y =
          (2 * β) * fderiv ℝ h₁ y (EuclideanSpace.single i 1) := fun i ↦ by
      have hlog : HasFDerivAt (fun z ↦ Real.log (h₁ z)) ((h₁ y)⁻¹ • fderiv ℝ h₁ y) y :=
        (hh₁_cd.differentiable (by simp) y).hasFDerivAt.log hh₁_pos.ne'
      have hgrad : optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ)) y =
          ((2 * β) * (h₁ y)⁻¹) • gradient h₁ y := by
        rw [optimalDrift_def]
        change (2 * β) • gradient (fun z ↦ Real.log (h₁ z)) y = _
        simp only [gradient, hlog.fderiv, map_smul, smul_smul]
      rw [hgrad, PiLp.smul_apply, smul_eq_mul]
      have hgi : (gradient h₁ y) i = fderiv ℝ h₁ y (EuclideanSpace.single i 1) := by
        have h1 := EuclideanSpace.inner_single_right i (1 : ℝ) (gradient h₁ y)
        simp only [one_mul, RCLike.conj_to_real] at h1
        rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]
      rw [hgi]; field_simp [hh₁_pos.ne']
    dsimp only [α]
    rw [mul_assoc, Finset.sum_mul]
    have hsum : (∑ i : Fin d, ξ i *
        optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ)) y i * h₁ y) =
        (2 * β) * ∑ i : Fin d, ξ i * fderiv ℝ h₁ y (EuclideanSpace.single i 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, hdrift i]; ring
    rw [hsum, ← mul_assoc, div_mul_eq_mul_div]
    have hdiv : (h : ℝ) * (2 * β) / √(2 * β) = (h : ℝ) * √(2 * β) := by
      rw [div_eq_iff hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt (by positivity)]
    rw [hdiv]
  have hsum_norm : |∑ i : Fin d, ξ i * fderiv ℝ h₁ y (EuclideanSpace.single i 1)| ≤
      Ξ₁ * ‖fderiv ℝ h₁ y‖ := by
    calc |∑ i : Fin d, ξ i * fderiv ℝ h₁ y (EuclideanSpace.single i 1)|
        ≤ ∑ i : Fin d, |ξ i * fderiv ℝ h₁ y (EuclideanSpace.single i 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, |ξ i| * ‖fderiv ℝ h₁ y‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [norm_euclideanSpace_single_one i] using
            (fderiv ℝ h₁ y).le_opNorm (EuclideanSpace.single i (1 : ℝ))
      _ = Ξ₁ * ‖fderiv ℝ h₁ y‖ := (Finset.sum_mul _ _ _).symm
  refine ⟨hα_h1, ?_, ?_⟩
  · rw [← abs_of_pos hh₁_pos, ← abs_mul, hα_h1, abs_mul, abs_of_nonneg (by positivity)]
    have hle : |∑ i : Fin d, ξ i * fderiv ℝ h₁ y (EuclideanSpace.single i 1)| ≤ Ξ₁ * M₁ :=
      hsum_norm.trans (mul_le_mul_of_nonneg_left hM1 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have := mul_le_mul_of_nonneg_left hle (mul_nonneg hh_pos.le hsqrt_pos.le)
    linarith
  · have hsq : (α * h₁ y) ^ 2 ≤ (2 * β) * (h : ℝ) ^ 2 * Ξ₁ ^ 2 * ‖fderiv ℝ h₁ y‖ ^ 2 := by
      rw [hα_h1, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← sq_abs (∑ _ : Fin d, _)]
      have hsq' : |∑ i : Fin d, ξ i * fderiv ℝ h₁ y (EuclideanSpace.single i 1)| ^ 2 ≤
          Ξ₁ ^ 2 * ‖fderiv ℝ h₁ y‖ ^ 2 := by
        calc |∑ i : Fin d, ξ i * fderiv ℝ h₁ y (EuclideanSpace.single i 1)| ^ 2
            ≤ (Ξ₁ * ‖fderiv ℝ h₁ y‖) ^ 2 := by gcongr
          _ = Ξ₁ ^ 2 * ‖fderiv ℝ h₁ y‖ ^ 2 := mul_pow _ _ 2
      calc (h : ℝ) ^ 2 * (2 * β) *
            |∑ i : Fin d, ξ i * fderiv ℝ h₁ y (EuclideanSpace.single i 1)| ^ 2
          ≤ (h : ℝ) ^ 2 * (2 * β) * (Ξ₁ ^ 2 * ‖fderiv ℝ h₁ y‖ ^ 2) := by gcongr
        _ = (2 * β) * (h : ℝ) ^ 2 * Ξ₁ ^ 2 * ‖fderiv ℝ h₁ y‖ ^ 2 := by ring
    have hdiv : α ^ 2 * h₁ y = (α * h₁ y) ^ 2 / h₁ y := by field_simp [hh₁_pos.ne']
    rw [hdiv]
    calc (α * h₁ y) ^ 2 / h₁ y
        ≤ ((2 * β) * (h : ℝ) ^ 2 * Ξ₁ ^ 2 * ‖fderiv ℝ h₁ y‖ ^ 2) / h₁ y := by gcongr
      _ = (2 * β) * (h : ℝ) ^ 2 * Ξ₁ ^ 2 * (‖fderiv ℝ h₁ y‖ ^ 2 / h₁ y) := by ring
      _ ≤ (2 * β) * (h : ℝ) ^ 2 * Ξ₁ ^ 2 * C_fish := by gcongr

private lemma oneStep_second_order_bound {β B M₂ h1y : ℝ} {h : ℝ≥0}
    (hβ : 0 < β) (hh_pos : 0 < (h : ℝ))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    {L : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)} (y : EuclideanSpace ℝ (Fin d))
    (ξ : Fin d → ℝ)
    (hg_pos : ∀ z, 0 < g z) (hg_le : ∀ z, g z ≤ B)
    (hH_le : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M₂)
    (hM2 : ∀ i j : Fin d,
      ∫ w, w i * w j * g (y + L w) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h) =
        (if i = j then (h : ℝ) * h1y else 0) +
        (2 * β) * (h : ℝ) ^ 2 *
          ∫ w, fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
            (EuclideanSpace.single i 1) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h)) :
    let μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 h
    let θ : (Fin d → ℝ) → ℝ := fun w ↦ ∑ i : Fin d, ξ i * w i
    let c : ℝ := (h : ℝ) * (∑ i : Fin d, (ξ i) ^ 2) / 2
    ‖(∫ w, ((θ w : ℂ) ^ 2 / 2) * (g (y + L w) : ℂ) ∂μ) - (c : ℂ) * (h1y : ℂ)‖ ≤
      β * (∑ i : Fin d, |ξ i|) ^ 2 * M₂ * (h : ℝ) ^ 2 := by
  intro μ θ c
  set G : (Fin d → ℝ) → ℝ := fun w ↦ g (y + L w)
  have hG_cont : Continuous G := hg_cd.continuous.comp (continuous_const.add L.continuous)
  have hEq : (fun w ↦ ((θ w : ℂ) ^ 2 / 2) * (G w : ℂ)) =
      fun w ↦ (((θ w) ^ 2 * G w / 2 : ℝ) : ℂ) :=
    funext fun w ↦ by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
  rw [hEq, integral_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  have hint_ij : ∀ i j : Fin d, Integrable (fun w ↦ w i * w j * G w) μ := fun i j ↦ by
    have hdom : Integrable (fun w ↦ B * (|w i| ^ 2 + |w j| ^ 2)) μ :=
      ((gaussianPi_abs_pow_integrable hh_pos i 2).add
        (gaussianPi_abs_pow_integrable hh_pos j 2)).const_mul B
    refine hdom.mono' (((continuous_apply i).mul (continuous_apply j)).mul
      hG_cont).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hg_pos _)]
    have h1 : |w i| * |w j| ≤ |w i| ^ 2 + |w j| ^ 2 := by
      nlinarith [sq_nonneg (|w i| - |w j|)]
    have h2 : G w ≤ B := hg_le _
    have h3 : 0 < G w := hg_pos _
    nlinarith [sq_nonneg |w i|, sq_nonneg |w j|]
  have hsplit : ∫ w, (θ w) ^ 2 * G w ∂μ =
      (h : ℝ) * (∑ i : Fin d, (ξ i) ^ 2) * h1y +
      (2 * β) * (h : ℝ) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ξ i * ξ j *
        ∫ w, fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
          (EuclideanSpace.single i 1) ∂μ := by
    have hpw : ∀ w : Fin d → ℝ, (θ w) ^ 2 * G w =
        ∑ i : Fin d, ∑ j : Fin d, (ξ i * ξ j) * (w i * w j * G w) := fun w ↦ by
      dsimp only [θ]; rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hpw]
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint_ij i j).const_mul _]
    have hinner : ∀ i : Fin d, ∫ w, ∑ j : Fin d, (ξ i * ξ j) * (w i * w j * G w) ∂μ =
        (ξ i) ^ 2 * ((h : ℝ) * h1y) +
        (2 * β) * (h : ℝ) ^ 2 * ∑ j : Fin d, ξ i * ξ j *
          ∫ w, fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
            (EuclideanSpace.single i 1) ∂μ := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ (hint_ij i j).const_mul _]
      have hM2' : ∀ j : Fin d, ∫ w, w i * w j * G w ∂μ =
          (if i = j then (h : ℝ) * h1y else 0) +
          (2 * β) * (h : ℝ) ^ 2 *
            ∫ w, fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
              (EuclideanSpace.single i 1) ∂μ := fun j ↦ hM2 i j
      simp_rw [integral_const_mul, hM2', mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [integral_div, hsplit]
  have hdiff : ((h : ℝ) * (∑ i : Fin d, (ξ i) ^ 2) * h1y +
      2 * β * (h : ℝ) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ξ i * ξ j *
        ∫ w, fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
          (EuclideanSpace.single i 1) ∂μ) / 2 - c * h1y =
      β * (h : ℝ) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ξ i * ξ j *
        ∫ w, fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
          (EuclideanSpace.single i 1) ∂μ := by
    dsimp only [c]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  have hpt : ∀ (i j : Fin d) (w : Fin d → ℝ),
      ‖fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1)‖ ≤ M₂ := fun i j w ↦ by
    calc ‖fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
            (EuclideanSpace.single i 1)‖
        ≤ ‖fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)‖ *
            ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          (fderiv ℝ (fderiv ℝ g) (y + L w) _).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ g) (y + L w)‖ *
            ‖EuclideanSpace.single j (1 : ℝ)‖) *
            ‖EuclideanSpace.single i (1 : ℝ)‖ := by
          gcongr; exact (fderiv ℝ (fderiv ℝ g) (y + L w)).le_opNorm _
      _ ≤ M₂ := by
          rw [norm_euclideanSpace_single_one, norm_euclideanSpace_single_one, mul_one, mul_one]
          exact hH_le _
  have hsum_bd : |∑ i : Fin d, ∑ j : Fin d, ξ i * ξ j *
      ∫ w, fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) ∂μ| ≤ (∑ i : Fin d, |ξ i|) ^ 2 * M₂ := by
    calc _ ≤ ∑ i : Fin d, |∑ j : Fin d, ξ i * ξ j *
            ∫ w, fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
              (EuclideanSpace.single i 1) ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |ξ i| * |ξ j| * M₂ := Finset.sum_le_sum fun i _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.norm_eq_abs]
            calc ‖∫ w, fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
                    (EuclideanSpace.single i 1) ∂μ‖
                ≤ ∫ w, ‖fderiv ℝ (fderiv ℝ g) (y + L w) (EuclideanSpace.single j 1)
                    (EuclideanSpace.single i 1)‖ ∂μ := norm_integral_le_integral_norm _
              _ ≤ ∫ _ : Fin d → ℝ, M₂ ∂μ :=
                  integral_mono
                    ((integrable_const M₂).mono'
                      ((((((hg_cd.fderiv_right (m := 1) (by simp)).fderiv_right (m := 0)
                        le_rfl).continuous.comp (continuous_const.add
                          L.continuous)).clm_apply continuous_const).clm_apply
                        continuous_const).norm.aestronglyMeasurable)
                      (ae_of_all _ fun w ↦ by
                        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt i j w))
                    (integrable_const M₂) (hpt i j)
              _ = M₂ := by rw [integral_const, probReal_univ, one_smul])
      _ = (∑ i : Fin d, |ξ i|) ^ 2 * M₂ := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [← Finset.sum_mul, ← sq]
  calc β * (h : ℝ) ^ 2 * |∑ i, ∑ j, _| ≤ β * (h : ℝ) ^ 2 * ((∑ i, |ξ i|) ^ 2 * M₂) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = β * (∑ i : Fin d, |ξ i|) ^ 2 * M₂ * (h : ℝ) ^ 2 := by ring

private lemma oneStep_taylor_remainder_bound {B α c h1y R₂ : ℝ} {h : ℝ≥0}
    (hh_pos : 0 < (h : ℝ)) (ξ : Fin d → ℝ)
    {G : (Fin d → ℝ) → ℝ} (hG_cont : Continuous G)
    (hG_nn : ∀ w, 0 ≤ G w) (hG_le : ∀ w, G w ≤ B)
    (hM0 : ∫ w, G w ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h) = h1y)
    (hI1 : ∫ w, Complex.I * ((∑ i : Fin d, ξ i * w i : ℝ) : ℂ) * (G w : ℂ)
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h) =
        Complex.I * (α : ℂ) * (h1y : ℂ))
    (hI2 : ‖(∫ w, (((∑ i : Fin d, ξ i * w i : ℝ) : ℂ) ^ 2 / 2) * (G w : ℂ)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h)) - (c : ℂ) * (h1y : ℂ)‖ ≤ R₂) :
    let μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 h
    let θ : (Fin d → ℝ) → ℝ := fun w ↦ ∑ i : Fin d, ξ i * w i
    ‖(∫ w, Complex.exp (Complex.I * (θ w : ℂ)) * (G w : ℂ) ∂μ) -
        ((1 + Complex.I * (α : ℂ) - (c : ℂ)) * (h1y : ℂ))‖ ≤
      ((B / 6) * (d : ℝ) ^ 2 * (∑ i : Fin d, |ξ i| ^ 3) *
        (∫ z : ℝ, |z| ^ 3 ∂gaussianReal 0 1)) * (h : ℝ) ^ (3 / 2 : ℝ) + R₂ := by
  intro μ θ
  have hB_nn : 0 ≤ B := (hG_nn 0).trans (hG_le 0)
  have hθ_cont : Continuous θ := by dsimp only [θ]; fun_prop
  have hG_int_c : Integrable (fun w ↦ (G w : ℂ)) μ :=
    (integrable_const B).mono' (Complex.continuous_ofReal.comp hG_cont).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (hG_nn w)]; exact hG_le w)
  have hI_int_c : Integrable (fun w ↦ Complex.exp (Complex.I * (θ w : ℂ)) * (G w : ℂ)) μ :=
    (integrable_const B).mono'
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        hθ_cont))).mul (Complex.continuous_ofReal.comp hG_cont)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (hG_nn w)]
        exact hG_le w)
  have hθG_int : Integrable (fun w ↦ Complex.I * (θ w : ℂ) * (G w : ℂ)) μ := by
    have hdom : Integrable (fun w ↦ B * ∑ i : Fin d, |ξ i| * |w i|) μ :=
      (integrable_finsetSum _ fun i _ ↦
        ((gaussianPi_abs_pow_integrable hh_pos i 1).congr
          (ae_of_all _ fun w ↦ by simp [pow_one])).const_mul |ξ i|).const_mul B
    refine hdom.mono'
      ((continuous_const.mul (Complex.continuous_ofReal.comp hθ_cont)).mul
        (Complex.continuous_ofReal.comp hG_cont)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (hG_nn w)]
    calc |θ w| * G w ≤ (∑ i : Fin d, |ξ i| * |w i|) * B := by
          refine mul_le_mul ?_ (hG_le w) (hG_nn w) (Finset.sum_nonneg fun _ _ ↦ by positivity)
          simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i : Fin d ↦ ξ i * w i) Finset.univ
      _ = B * ∑ i : Fin d, |ξ i| * |w i| := mul_comm _ _
  have hθ2G_int : Integrable (fun w ↦ ((θ w : ℂ) ^ 2 / 2) * (G w : ℂ)) μ := by
    have hdom : Integrable (fun w ↦ (B * (d : ℝ) / 2) * ∑ i : Fin d, (ξ i) ^ 2 * |w i| ^ 2) μ :=
      (integrable_finsetSum _ fun i _ ↦
        (gaussianPi_abs_pow_integrable hh_pos i 2).const_mul ((ξ i) ^ 2)).const_mul _
    refine hdom.mono'
      ((((Complex.continuous_ofReal.comp hθ_cont).pow 2).div_const 2).mul
        (Complex.continuous_ofReal.comp hG_cont)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (hG_nn w), Complex.norm_ofNat]
    have hcs : |θ w| ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, (ξ i) ^ 2 * |w i| ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin d ↦ (1 : ℝ)) (fun i : Fin d ↦ ξ i * w i)
      simpa [θ, sq_abs, mul_pow] using h1
    have hGw_nn : 0 ≤ G w := hG_nn w
    calc |θ w| ^ 2 / 2 * G w ≤ ((d : ℝ) * ∑ i : Fin d, (ξ i) ^ 2 * |w i| ^ 2) / 2 * B :=
          mul_le_mul (by gcongr) (hG_le w) hGw_nn (by positivity)
      _ = B * (d : ℝ) / 2 * ∑ i : Fin d, (ξ i) ^ 2 * |w i| ^ 2 := by ring
  have hsplit_int : (∫ w, Complex.exp (Complex.I * (θ w : ℂ)) * (G w : ℂ) ∂μ) -
        ((1 + Complex.I * (α : ℂ) - (c : ℂ)) * (h1y : ℂ)) =
      (∫ w, (Complex.exp (Complex.I * (θ w : ℂ)) -
          (1 + Complex.I * (θ w : ℂ) - (θ w : ℂ) ^ 2 / 2)) * (G w : ℂ) ∂μ) -
      ((∫ w, ((θ w : ℂ) ^ 2 / 2) * (G w : ℂ) ∂μ) - (c : ℂ) * (h1y : ℂ)) := by
    have hadd_int : Integrable (fun w ↦ (G w : ℂ) + Complex.I * (θ w : ℂ) * (G w : ℂ)) μ :=
      hG_int_c.add hθG_int
    have hpoly_int : Integrable
        (fun w ↦ (1 + Complex.I * (θ w : ℂ) - (θ w : ℂ) ^ 2 / 2) * (G w : ℂ)) μ := by
      have h1 : Integrable (fun w ↦ (G w : ℂ) + Complex.I * (θ w : ℂ) * (G w : ℂ) -
          ((θ w : ℂ) ^ 2 / 2) * (G w : ℂ)) μ := hadd_int.sub hθ2G_int
      exact h1.congr (ae_of_all _ fun _ ↦ by ring)
    have hlin : ∫ w, (1 + Complex.I * (θ w : ℂ) - (θ w : ℂ) ^ 2 / 2) * (G w : ℂ) ∂μ =
        (h1y : ℂ) + Complex.I * (α : ℂ) * (h1y : ℂ) -
          ∫ w, ((θ w : ℂ) ^ 2 / 2) * (G w : ℂ) ∂μ := by
      have hpw : ∀ w, (1 + Complex.I * (θ w : ℂ) - (θ w : ℂ) ^ 2 / 2) * (G w : ℂ) =
          (G w : ℂ) + Complex.I * (θ w : ℂ) * (G w : ℂ) - ((θ w : ℂ) ^ 2 / 2) * (G w : ℂ) :=
        fun _ ↦ by ring
      simp_rw [hpw]
      rw [integral_sub hadd_int hθ2G_int, integral_add hG_int_c hθG_int,
        integral_complex_ofReal, hM0, hI1]
    have hsub : ∫ w, (Complex.exp (Complex.I * (θ w : ℂ)) -
          (1 + Complex.I * (θ w : ℂ) - (θ w : ℂ) ^ 2 / 2)) * (G w : ℂ) ∂μ =
        (∫ w, Complex.exp (Complex.I * (θ w : ℂ)) * (G w : ℂ) ∂μ) -
          ∫ w, (1 + Complex.I * (θ w : ℂ) - (θ w : ℂ) ^ 2 / 2) * (G w : ℂ) ∂μ := by
      have hpw : ∀ w, (Complex.exp (Complex.I * (θ w : ℂ)) -
            (1 + Complex.I * (θ w : ℂ) - (θ w : ℂ) ^ 2 / 2)) * (G w : ℂ) =
          Complex.exp (Complex.I * (θ w : ℂ)) * (G w : ℂ) -
            (1 + Complex.I * (θ w : ℂ) - (θ w : ℂ) ^ 2 / 2) * (G w : ℂ) :=
        fun _ ↦ sub_mul _ _ _
      simp_rw [hpw]; exact integral_sub hI_int_c hpoly_int
    rw [hsub, hlin]; ring
  rw [hsplit_int]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hI2)
  have hrem_int : Integrable (fun w ↦
      (B / 6) * ((d : ℝ) ^ 2 * ∑ i : Fin d, |ξ i| ^ 3 * |w i| ^ 3)) μ :=
    ((integrable_finsetSum _ fun i _ ↦
      (gaussianPi_abs_pow_integrable hh_pos i 3).const_mul (|ξ i| ^ 3)).const_mul
      ((d : ℝ) ^ 2)).const_mul (B / 6)
  have hrem_le : ∀ w : Fin d → ℝ,
      ‖(Complex.exp (Complex.I * (θ w : ℂ)) -
          (1 + Complex.I * (θ w : ℂ) - (θ w : ℂ) ^ 2 / 2)) * (G w : ℂ)‖ ≤
        (B / 6) * ((d : ℝ) ^ 2 * ∑ i : Fin d, |ξ i| ^ 3 * |w i| ^ 3) := fun w ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hG_nn w)]
    have hcube : |θ w| ^ 3 ≤ (d : ℝ) ^ 2 * ∑ i : Fin d, |ξ i| ^ 3 * |w i| ^ 3 := by
      by_cases hd0 : d = 0
      · subst hd0; simp [θ]
      · have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
        have habs : |θ w| ≤ ∑ i : Fin d, |ξ i| * |w i| := by
          simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i : Fin d ↦ ξ i * w i) Finset.univ
        have hconv : ((∑ i : Fin d, (1 / (d : ℝ)) * (|ξ i| * |w i|)) ^ 3) ≤
            ∑ i : Fin d, (1 / (d : ℝ)) * (|ξ i| * |w i|) ^ 3 := by
          have := (convexOn_pow 3).map_sum_le
            (t := Finset.univ) (w := fun _ : Fin d ↦ (1 / (d : ℝ)))
            (p := fun i : Fin d ↦ |ξ i| * |w i|)
            (fun _ _ ↦ by positivity)
            (by simp [hd_pos.ne'])
            (fun _ _ ↦ Set.mem_Ici.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
          simpa [smul_eq_mul] using this
        rw [← Finset.mul_sum, mul_pow, ← Finset.mul_sum] at hconv
        have h1 : (∑ i : Fin d, |ξ i| * |w i|) ^ 3 ≤
            (d : ℝ) ^ 2 * ∑ i : Fin d, (|ξ i| * |w i|) ^ 3 := by
          have := mul_le_mul_of_nonneg_left hconv (pow_nonneg hd_pos.le 3)
          have hL : (d : ℝ) ^ 3 * ((1 / (d : ℝ)) ^ 3 * (∑ i : Fin d, |ξ i| * |w i|) ^ 3) =
              (∑ i : Fin d, |ξ i| * |w i|) ^ 3 := by field_simp [hd_pos.ne']
          have hR : (d : ℝ) ^ 3 * (1 / (d : ℝ) * ∑ i : Fin d, (|ξ i| * |w i|) ^ 3) =
              (d : ℝ) ^ 2 * ∑ i : Fin d, (|ξ i| * |w i|) ^ 3 := by field_simp [hd_pos.ne']
          linarith
        calc |θ w| ^ 3 ≤ (∑ i : Fin d, |ξ i| * |w i|) ^ 3 := by gcongr
          _ ≤ (d : ℝ) ^ 2 * ∑ i : Fin d, (|ξ i| * |w i|) ^ 3 := h1
          _ = (d : ℝ) ^ 2 * ∑ i : Fin d, |ξ i| ^ 3 * |w i| ^ 3 := by
              congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 3
    calc ‖Complex.exp (Complex.I * (θ w : ℂ)) -
            (1 + Complex.I * (θ w : ℂ) - (θ w : ℂ) ^ 2 / 2)‖ * G w
        ≤ (|θ w| ^ 3 / 6) * B := mul_le_mul (norm_cexp_I_mul_sub_quad_le _)
          (hG_le w) (hG_nn w) (by positivity)
      _ ≤ (((d : ℝ) ^ 2 * ∑ i : Fin d, |ξ i| ^ 3 * |w i| ^ 3) / 6) * B := by gcongr
      _ = (B / 6) * ((d : ℝ) ^ 2 * ∑ i : Fin d, |ξ i| ^ 3 * |w i| ^ 3) := by ring
  calc ‖∫ w, (Complex.exp (Complex.I * (θ w : ℂ)) -
            (1 + Complex.I * (θ w : ℂ) - (θ w : ℂ) ^ 2 / 2)) * (G w : ℂ) ∂μ‖
      ≤ ∫ w, ‖(Complex.exp (Complex.I * (θ w : ℂ)) -
            (1 + Complex.I * (θ w : ℂ) - (θ w : ℂ) ^ 2 / 2)) * (G w : ℂ)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w, (B / 6) * ((d : ℝ) ^ 2 * ∑ i : Fin d, |ξ i| ^ 3 * |w i| ^ 3) ∂μ :=
        integral_mono (hrem_int.mono'
          (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            hθ_cont))).sub ((continuous_const.add (continuous_const.mul
              (Complex.continuous_ofReal.comp hθ_cont))).sub
              (((Complex.continuous_ofReal.comp hθ_cont).pow 2).div_const 2))).mul
            (Complex.continuous_ofReal.comp hG_cont)).norm.aestronglyMeasurable
          (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hrem_le w))
          hrem_int hrem_le
    _ = ((B / 6) * (d : ℝ) ^ 2 * (∑ i : Fin d, |ξ i| ^ 3) *
          (∫ z : ℝ, |z| ^ 3 ∂gaussianReal 0 1)) * (h : ℝ) ^ (3 / 2 : ℝ) := by
        rw [integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun i _ ↦
            (gaussianPi_abs_pow_integrable hh_pos i 3).const_mul _]
        have hterm : ∀ i : Fin d,
            ∫ w, |ξ i| ^ 3 * |w i| ^ 3 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h) =
            |ξ i| ^ 3 * ((h : ℝ) ^ (3 / 2 : ℝ) * ∫ z : ℝ, |z| ^ 3 ∂gaussianReal 0 1) := fun i ↦ by
          have hmp : ∫ w : Fin d → ℝ, |w i| ^ 3 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h) =
              ∫ x : ℝ, |x| ^ 3 ∂gaussianReal 0 h := by
            have h1 := integral_map (μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 h)
              (φ := Function.eval i) (measurable_pi_apply i).aemeasurable
              (f := fun x : ℝ ↦ |x| ^ 3)
              (by fun_prop : Continuous fun x : ℝ ↦ |x| ^ 3).aestronglyMeasurable
            rw [(measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 h) i).map_eq] at h1
            exact h1.symm
          rw [integral_const_mul, hmp, integral_abs_pow_three_gaussianReal hh_pos]
        simp_rw [hterm, ← Finset.sum_mul]; ring

/-- Uniform one-step `O(h^{3/2})` characteristic-function approximation for the tilted Gaussian
transition weighted by `h_λ`, with drift shift `α` and quadratic variance compensation `c`. -/
theorem exists_oneStep_charFun_bound {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ t : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (ht : (t₀ : ℝ) + (t : ℝ) < (T₀ : ℝ)) (ξ : Fin d → ℝ) :
    ∃ C_step ≥ 0, ∀ ⦃r₁ r₂ : ℝ≥0⦄, r₁ < r₂ → r₂ ≤ t → ∀ y : EuclideanSpace ℝ (Fin d),
      let h : ℝ≥0 := r₂ - r₁
      let α : ℝ := ((h : ℝ) / √(2 * β)) *
        ∑ i : Fin d, ξ i * optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ)) y i
      let c : ℝ := (h : ℝ) * (∑ i : Fin d, (ξ i) ^ 2) / 2
      ‖Complex.exp (-Complex.I * (α : ℂ) + (c : ℂ)) *
          (∫ w : Fin d → ℝ,
            Complex.exp (Complex.I * ∑ i : Fin d, (ξ i : ℂ) * (w i : ℂ)) *
              (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₂ : ℝ))
                (y + √(2 * β) • WithLp.toLp 2 w) : ℂ)
            ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h)) -
        (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ)) y : ℂ)‖ ≤
        C_step * (h : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨B, M₁, M₂, C_fish, hB_nn, hM₁_nn, hM₂_nn, hCf_nn, hbd⟩ :=
    exists_uniform_hLambda_bounds hf hT hβ hlam ht
  set Ξ₁ : ℝ := ∑ i : Fin d, |ξ i|
  set Ξ₂ : ℝ := ∑ i : Fin d, (ξ i) ^ 2
  set E_c : ℝ := Real.exp ((t : ℝ) * Ξ₂ / 2)
  set K3 : ℝ := ∫ z : ℝ, |z| ^ 3 ∂gaussianReal 0 1
  have hK3_nn : 0 ≤ K3 := integral_nonneg fun _ ↦ by positivity
  set C_2nd : ℝ := β * Ξ₁ ^ 2 * M₂
  set C_3rd : ℝ := (B / 6) * (d : ℝ) ^ 2 * (∑ i : Fin d, |ξ i| ^ 3) * K3
  set C_al : ℝ := β * Ξ₁ ^ 2 * C_fish
  set C_cc : ℝ := Ξ₂ ^ 2 / 2 * B
  set C_cr : ℝ := (Ξ₂ / 2) * √(2 * β) * Ξ₁ * M₁
  set C_step : ℝ := E_c * (C_3rd + (C_2nd + C_al + C_cc + C_cr) * √(t : ℝ))
  refine ⟨C_step, by positivity, fun r₁ r₂ hr₁₂ hr₂t y ↦ ?_⟩
  intro h α c
  have hh_pos : 0 < (h : ℝ) := by
    dsimp only [h]; rw [NNReal.coe_sub hr₁₂.le]; exact sub_pos.2 (NNReal.coe_lt_coe.2 hr₁₂)
  have hh_le_t : (h : ℝ) ≤ (t : ℝ) := by
    dsimp only [h]; rw [NNReal.coe_sub hr₁₂.le]
    linarith [NNReal.coe_le_coe.2 hr₂t, r₁.coe_nonneg]
  have hh_sq_le : (h : ℝ) ^ 2 ≤ √(t : ℝ) * (h : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : (h : ℝ) ^ (1 / 2 : ℝ) ≤ √(t : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hh_pos.le hh_le_t (by norm_num)
    have h2 : (h : ℝ) ^ 2 = (h : ℝ) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hh_pos]; norm_num
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hc_nn : 0 ≤ c := by dsimp only [c, Ξ₂]; positivity
  have hexpc_le : Real.exp c ≤ E_c := Real.exp_le_exp.2 (by dsimp only [c, Ξ₂]; gcongr)
  have hr₁_le : (t₀ : ℝ) + (r₁ : ℝ) ≤ (t₀ : ℝ) + (t : ℝ) := by
    linarith [NNReal.coe_le_coe.2 (hr₁₂.le.trans hr₂t)]
  have hr₂_le : (t₀ : ℝ) + (r₂ : ℝ) ≤ (t₀ : ℝ) + (t : ℝ) := by
    linarith [NNReal.coe_le_coe.2 hr₂t]
  have hr₁_lt_T : (t₀ : ℝ) + (r₁ : ℝ) < (T₀ : ℝ) := hr₁_le.trans_lt ht
  have hr₂_lt_T : (t₀ : ℝ) + (r₂ : ℝ) < (T₀ : ℝ) := hr₂_le.trans_lt ht
  set μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 h
  set g := hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₂ : ℝ))
  set h₁ := hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))
  let L : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    √(2 * β) • (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap
  let G : (Fin d → ℝ) → ℝ := fun w ↦ g (y + L w)
  have hg_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    contDiff_hLambda_space hf hT hβ hlam hr₂_lt_T
  have hG_cont : Continuous G := hg_cd.continuous.comp (continuous_const.add L.continuous)
  obtain ⟨hM0, hM1, hM2⟩ :=
    oneStep_moment_identities hf hT hβ hlam ht hr₁₂ hr₂t hbd y
  obtain ⟨hα_h1, hα_h1_le, hα_sq_h1_le⟩ :=
    oneStep_drift_bounds hf hT hβ hlam hr₁_lt_T hh_pos y ξ
      (hbd _ hr₁_le y).2.1 (hbd _ hr₁_le y).2.2.2
  have hI1_eq : ∫ w, Complex.I * ((∑ i : Fin d, ξ i * w i : ℝ) : ℂ) * (G w : ℂ) ∂μ =
      Complex.I * (α : ℂ) * (h₁ y : ℂ) := by
    have hreal : ∫ w, (∑ i : Fin d, ξ i * w i) * G w ∂μ = α * h₁ y := by
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ ↦ by
        have hdom : Integrable (fun w ↦ B * |ξ i| * |w i|) μ :=
          ((gaussianPi_abs_pow_integrable hh_pos i 1).congr
            (ae_of_all _ fun w ↦ by simp [pow_one])).const_mul (B * |ξ i|)
        refine hdom.mono' ((continuous_const.mul (continuous_apply i)).mul
          hG_cont).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (hLambda_pos hf hT hβ hlam hr₂_lt_T _)]
        have hGw : G w ≤ B := (hbd _ hr₂_le (y + L w)).1
        calc |ξ i| * |w i| * G w ≤ |ξ i| * |w i| * B := by gcongr
          _ = B * |ξ i| * |w i| := by ring]
      have hM1' : ∀ i : Fin d, ∫ w, w i * G w ∂μ =
          (h : ℝ) * √(2 * β) * fderiv ℝ h₁ y (EuclideanSpace.single i 1) := hM1
      simp_rw [mul_assoc, integral_const_mul, hM1']
      rw [hα_h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hEq : (fun w ↦ Complex.I * ((∑ i : Fin d, ξ i * w i : ℝ) : ℂ) * (G w : ℂ)) =
        fun w ↦ Complex.I * (((∑ i : Fin d, ξ i * w i) * G w : ℝ) : ℂ) :=
      funext fun w ↦ by rw [Complex.ofReal_mul, mul_assoc]
    rw [hEq, integral_const_mul, integral_complex_ofReal, hreal, Complex.ofReal_mul, mul_assoc]
  have hI2_bound :
      ‖(∫ w, (((∑ i : Fin d, ξ i * w i : ℝ) : ℂ) ^ 2 / 2) * (G w : ℂ) ∂μ) -
        (c : ℂ) * (h₁ y : ℂ)‖ ≤ C_2nd * (h : ℝ) ^ 2 :=
    oneStep_second_order_bound hβ hh_pos hg_cd y ξ
      (hLambda_pos hf hT hβ hlam hr₂_lt_T) (fun z ↦ (hbd _ hr₂_le z).1)
      (fun z ↦ (hbd _ hr₂_le z).2.2.1) hM2
  have hI3_bound :
      ‖(∫ w, Complex.exp (Complex.I * ((∑ i : Fin d, ξ i * w i : ℝ) : ℂ)) * (G w : ℂ) ∂μ) -
          ((1 + Complex.I * (α : ℂ) - (c : ℂ)) * (h₁ y : ℂ))‖ ≤
        C_3rd * (h : ℝ) ^ (3 / 2 : ℝ) + C_2nd * (h : ℝ) ^ 2 :=
    oneStep_taylor_remainder_bound hh_pos ξ hG_cont
      (fun w ↦ (hLambda_pos hf hT hβ hlam hr₂_lt_T _).le)
      (fun w ↦ (hbd _ hr₂_le _).1) hM0 hI1_eq hI2_bound
  set I_int : ℂ :=
    ∫ w : Fin d → ℝ, Complex.exp (Complex.I * ((∑ i : Fin d, ξ i * w i : ℝ) : ℂ)) * (G w : ℂ) ∂μ
  have hI_eq : ∫ w : Fin d → ℝ,
      Complex.exp (Complex.I * ∑ i : Fin d, (ξ i : ℂ) * (w i : ℂ)) *
        (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₂ : ℝ))
          (y + √(2 * β) • WithLp.toLp 2 w) : ℂ) ∂μ = I_int := by
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only [G, L]; push_cast; rfl
  rw [hI_eq]
  have hdecomp : Complex.exp (-Complex.I * (α : ℂ) + (c : ℂ)) * I_int - (h₁ y : ℂ) =
      Complex.exp (-Complex.I * (α : ℂ) + (c : ℂ)) *
        (I_int - (1 + Complex.I * (α : ℂ) - (c : ℂ)) * (h₁ y : ℂ)) +
      (Complex.exp (-Complex.I * (α : ℂ) + (c : ℂ)) *
        (1 + Complex.I * (α : ℂ) - (c : ℂ)) - 1) * (h₁ y : ℂ) := by ring
  rw [hdecomp]
  have hnorm_pref : ‖Complex.exp (-Complex.I * (α : ℂ) + (c : ℂ))‖ = Real.exp c := by
    rw [Complex.exp_add, norm_mul, show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_ofReal]
  have hterm1 : ‖Complex.exp (-Complex.I * (α : ℂ) + (c : ℂ)) *
      (I_int - (1 + Complex.I * (α : ℂ) - (c : ℂ)) * (h₁ y : ℂ))‖ ≤
      E_c * (C_3rd * (h : ℝ) ^ (3 / 2 : ℝ) + C_2nd * (h : ℝ) ^ 2) := by
    rw [norm_mul, hnorm_pref]
    exact mul_le_mul hexpc_le hI3_bound (norm_nonneg _) (by positivity)
  have hterm2 : ‖(Complex.exp (-Complex.I * (α : ℂ) + (c : ℂ)) *
        (1 + Complex.I * (α : ℂ) - (c : ℂ)) - 1) * (h₁ y : ℂ)‖ ≤
      E_c * (C_al + C_cc + C_cr) * (h : ℝ) ^ 2 :=
    prefactor_error_bound (hLambda_pos hf hT hβ hlam hr₁_lt_T y)
      (hbd _ hr₁_le y).1 hc_nn rfl hexpc_le hα_h1_le hα_sq_h1_le
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ E_c * (C_3rd * (h : ℝ) ^ (3 / 2 : ℝ) + C_2nd * (h : ℝ) ^ 2) +
          E_c * (C_al + C_cc + C_cr) * (h : ℝ) ^ 2 := add_le_add hterm1 hterm2
    _ = E_c * (C_3rd * (h : ℝ) ^ (3 / 2 : ℝ) + (C_2nd + C_al + C_cc + C_cr) * (h : ℝ) ^ 2) := by
          ring
    _ ≤ E_c * (C_3rd * (h : ℝ) ^ (3 / 2 : ℝ) +
          (C_2nd + C_al + C_cc + C_cr) * (√(t : ℝ) * (h : ℝ) ^ (3 / 2 : ℝ))) := by gcongr
    _ = C_step * (h : ℝ) ^ (3 / 2 : ℝ) := by dsimp only [C_step]; ring

end OneStepEstimate

end Papers.arxiv_2605_24485

end
