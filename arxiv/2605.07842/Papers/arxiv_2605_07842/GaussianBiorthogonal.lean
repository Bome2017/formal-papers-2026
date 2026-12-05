module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Baixiang Wu, Jun Xian, "Stable
   phase retrieval from short-time linear canonical transforms of signals in Gaussian
   shift-invariant spaces", arXiv:2605.07842, https://arxiv.org/abs/2605.07842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07842.GaussianRiesz

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.Continuous

/-!
# Gram Structure and Biorthogonal Expansions in Gaussian Shift-Invariant Spaces

This module establishes the closed-form Gaussian Gram inner products, dual expansion of basis
translates, and unconditional pointwise / compactly uniform biorthogonal expansions in
`V_β^∞(φ)` and `V_{β/2}^∞(φ_ξ)` (Proposition 2.1, Eq. (12)–(13)) for `arXiv:2605.07842`:

1. **Closed-form Gram matrix (`l2Inner_translate_tensorGaussian`)**:
   `l2Inner (T_{(β/2) m} φ_ξ) (T_{(β/2) n} φ_ξ) =
     (σ √π / √2) exp(-ξ² / (2 σ²)) exp(-β² (m - n)² / (8 σ²))`.
2. **Dual expansion of single translates (`translate_tensorGaussian_eq_tsum_dual`)**:
   `φ_ξ(t - (β / 2) m) = ∑' n : ℤ, G_{m, n} φ̃_ξ(t - (β / 2) n)` for all `t : ℝ`.
3. **Pointwise and compactly uniform biorthogonal expansions (`prop.bio.expa`)**:
   `biorthogonal_expansion_tensorGaussian`,
   `tendstoUniformlyOn_biorthogonal_expansion_tensorGaussian`,
   `biorthogonal_expansion_gaussian`, and `tendstoUniformlyOn_biorthogonal_expansion_gaussian`.

## Main declarations

* `l2Inner_translate_tensorGaussian`, `translate_tensorGaussian_eq_tsum_dual`
* `biorthogonal_expansion_tensorGaussian`,
  `tendstoUniformlyOn_biorthogonal_expansion_tensorGaussian`
* `biorthogonal_expansion_gaussian`, `tendstoUniformlyOn_biorthogonal_expansion_gaussian`

## Source correspondence

Corresponds to Section 2 (Subsection 2.2, Proposition 2.1, Eq. (12)–(13)) and Section 3
of `stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2605_07842

private lemma lintegral_enorm_tsum_lt_top {f : ℤ → ℝ → ℂ}
    (hint : ∀ n : ℤ, Integrable (f n) volume)
    (hsum : Summable fun n : ℤ ↦ ∫ u : ℝ, ‖f n u‖) :
    (∑' n : ℤ, ∫⁻ u : ℝ, ‖f n u‖ₑ ∂volume) ≠ ⊤ := by
  have heq : (∑' n : ℤ, ∫⁻ u : ℝ, ‖f n u‖ₑ ∂volume) =
      ENNReal.ofReal (∑' n : ℤ, ∫ u : ℝ, ‖f n u‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum]
    refine tsum_congr fun n ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hint n).norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun _ ↦ (ofReal_norm _).symm
  rw [heq]; exact ENNReal.ofReal_ne_top

/-! ### Closed-Form Gram Inner Products and Dual Expansion of Basis Translates -/

private lemma summable_int_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ ↦ Real.exp (-a * (n : ℝ) ^ 2) := by
  have hgeom : Summable fun n : ℕ ↦ (Real.exp (-a)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  have hnat : Summable fun n : ℕ ↦ Real.exp (-a * ((n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun n ↦ ?_) hgeom
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | n
      · simp
      · have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, hnat.congr fun n ↦ by push_cast; ring_nf⟩

private lemma tensorGaussian_real_mul_self (σ ξ u v : ℝ) :
    ((tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ u).re *
        (tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ v).re) =
      Real.exp (-(2 / σ ^ 2) * ((u + v) / 2 - ξ / 2) ^ 2) *
        Real.exp (-ξ ^ 2 / (2 * σ ^ 2) - (u - v) ^ 2 / (2 * σ ^ 2)) := by
  simp only [tensorProd_apply, gaussianGen_apply, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re, ← Real.exp_add]
  congr 1; ring_nf

private lemma tensorGaussian_im_zero (σ ξ u : ℝ) :
    (tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ u).im = 0 := by
  simp only [tensorProd_apply, gaussianGen_apply, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma tensorGaussian_eq_ofReal (σ ξ u : ℝ) :
    tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ u =
      ((tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ u).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (tensorGaussian_im_zero σ ξ u))).symm

/-- Exact closed-form Gram inner product of `(β / 2)`-translates of `φ_ξ`:
`l2Inner (T_{(β/2) m} φ_ξ) (T_{(β/2) n} φ_ξ) =
  (σ √π / √2) exp(-ξ² / (2 σ²)) exp(-β² (m - n)² / (8 σ²))`. -/
theorem l2Inner_translate_tensorGaussian {σ β : ℝ} (hσ : 0 < σ) (_hβ : 0 < β) (ξ : ℝ) (m n : ℤ) :
    l2Inner (fun t : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * m))
        (fun t : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * n)) =
      (((σ * Real.sqrt Real.pi / Real.sqrt 2) * Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) *
        Real.exp (-β ^ 2 * ((m - n : ℤ) : ℝ) ^ 2 / (8 * σ ^ 2)) : ℝ) : ℂ) := by
  let c₀ : ℝ := Real.exp (-ξ ^ 2 / (2 * σ ^ 2) -
    ((β / 2 * m : ℝ) - (β / 2 * n : ℝ)) ^ 2 / (2 * σ ^ 2))
  let s₀ : ℝ := (β / 2 * m + β / 2 * n) / 2 + ξ / 2
  have hint :
      (∫ t : ℝ,
        tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * m) *
          star (tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * n))) =
      ((∫ t : ℝ, c₀ * Real.exp (-(2 / σ ^ 2) * (t - s₀) ^ 2) : ℝ) : ℂ) := by
    have hof :
        ((∫ t : ℝ, c₀ * Real.exp (-(2 / σ ^ 2) * (t - s₀) ^ 2) : ℝ) : ℂ) =
          ∫ t : ℝ, ((c₀ * Real.exp (-(2 / σ ^ 2) * (t - s₀) ^ 2) : ℝ) : ℂ) :=
      (integral_ofReal).symm
    rw [hof]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have hstar :
        star (tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * n)) =
          ((tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * n)).re : ℂ) := by
      rw [Complex.star_def, Complex.conj_eq_iff_im.mpr (tensorGaussian_im_zero σ ξ _)]
      exact tensorGaussian_eq_ofReal σ ξ _
    rw [tensorGaussian_eq_ofReal σ ξ (t - (β / 2) * m), hstar, ← Complex.ofReal_mul,
      tensorGaussian_real_mul_self]
    congr 1
    have h1 : (t - (β / 2) * (m : ℝ) + (t - (β / 2) * (n : ℝ))) / 2 - ξ / 2 = t - s₀ := by
      dsimp only [s₀]; ring
    have h2 : t - (β / 2) * (m : ℝ) - (t - (β / 2) * (n : ℝ)) =
        (β / 2 * (n : ℝ) - β / 2 * (m : ℝ)) := by ring
    have h3 : (β / 2 * (n : ℝ) - β / 2 * (m : ℝ)) ^ 2 =
        (β / 2 * (m : ℝ) - β / 2 * (n : ℝ)) ^ 2 := by ring
    rw [h1, h2, h3]; dsimp only [c₀]; ring
  rw [l2Inner_apply, hint, integral_const_mul,
    integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(2 / σ ^ 2) * x ^ 2)) s₀,
    integral_gaussian (2 / σ ^ 2)]
  congr 1
  have hpi : Real.sqrt (Real.pi / (2 / σ ^ 2)) = σ * Real.sqrt Real.pi / Real.sqrt 2 := by
    rw [show Real.pi / (2 / σ ^ 2) = σ ^ 2 * (Real.pi / 2) by field_simp [hσ.ne'],
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le, Real.sqrt_div Real.pi_pos.le]; ring
  have hexp :
      c₀ = Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) *
        Real.exp (-β ^ 2 * ((m - n : ℤ) : ℝ) ^ 2 / (8 * σ ^ 2)) := by
    dsimp only [c₀]; rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hpi, hexp]; ring

private lemma fourier_translate_fun {f : ℝ → ℂ} (a γ : ℝ) :
    𝓕 (fun t : ℝ ↦ f (t - a)) γ =
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (γ : ℂ)) * 𝓕 f γ := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_add_right_eq_self _ a, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; simp only [add_sub_cancel_right, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]; congr 2; push_cast; ring

/-- Pointwise expansion of `φ_ξ(t - (β / 2) m)` in terms of the dual translates
`φ̃_ξ(t - (β / 2) n)`:
`φ_ξ(t - (β / 2) m) = ∑' n : ℤ, G_{m, n} φ̃_ξ(t - (β / 2) n)`. -/
theorem translate_tensorGaussian_eq_tsum_dual {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ξ : ℝ)
    (m : ℤ) (t : ℝ) :
    tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * m) =
      ∑' n : ℤ,
        l2Inner
          (fun u : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (u - (β / 2) * m))
          (fun u : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (u - (β / 2) * n)) *
        dualTensorGaussian σ β ξ (t - (β / 2) * n) := by
  let φξ : ℝ → ℂ := tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ
  let φξt : ℝ → ℂ := dualTensorGaussian σ β ξ
  let G : ℤ → ℂ := fun n ↦
    l2Inner (fun u : ℝ ↦ φξ (u - (β / 2) * m)) (fun u : ℝ ↦ φξ (u - (β / 2) * n))
  have hinv_m :
      φξ (t - (β / 2) * m) =
        ∫ γ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (γ : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * ((β / 2 * m : ℝ) : ℂ) * (γ : ℂ)) *
            𝓕 φξ γ) := by
    let fm : ℝ → ℂ := fun u ↦ φξ (u - (β / 2) * m)
    have hcm : Continuous fm := by
      dsimp only [fm, φξ, tensorProd_apply, gaussianGen_apply]; fun_prop
    have him1 : Integrable fm volume := (integrable_tensorGaussian hσ ξ).comp_sub_right _
    have hfm_eq : 𝓕 fm = fun γ : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * ((β / 2 * m : ℝ) : ℂ) * (γ : ℂ)) * 𝓕 φξ γ :=
      funext fun γ ↦ fourier_translate_fun ((β / 2) * m) γ
    have hft1 : Integrable (𝓕 fm) volume := by
      rw [hfm_eq]
      have hdom : Integrable (fun γ : ℝ ↦
          (Real.sqrt Real.pi * σ * Real.exp (-ξ ^ 2 / (4 * σ ^ 2))) *
            Real.exp (-(Real.pi ^ 2 * σ ^ 2) * γ ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi ^ 2 * σ ^ 2)).const_mul _
      have hcont_f : Continuous (fun γ : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ((β / 2 * m : ℝ) : ℂ) * (γ : ℂ)) *
            𝓕 φξ γ) :=
        (by fun_prop : Continuous fun γ : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ((β / 2 * m : ℝ) : ℂ) * (γ : ℂ))).mul
          (integrable_tensorGaussian hσ ξ).continuous_fourier
      refine hdom.mono' hcont_f.aestronglyMeasurable (Eventually.of_forall fun γ ↦ ?_)
      rw [norm_mul, show -2 * Real.pi * Complex.I * ((β / 2 * m : ℝ) : ℂ) * (γ : ℂ) =
        ((-2 * Real.pi * (β / 2 * m) * γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      dsimp only [φξ]
      rw [fourier_tensorGaussian hσ ξ γ,
        show -((Real.pi * γ * ξ : ℝ) : ℂ) * Complex.I =
          ((-(Real.pi * γ * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      simp only [neg_mul, le_rfl]
    have hpt := congrFun (hcm.fourierInv_fourier_eq him1 hft1) t
    rw [Real.fourierInv_eq'] at hpt
    refine hpt.symm.trans (integral_congr_ae (.of_forall fun γ ↦ ?_))
    dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, hfm_eq]; congr 2; push_cast; ring
  have hpsi_series (γ : ℝ) :
      ((Gabor.periodizationPsi φξ (β / 2) γ : ℝ) : ℂ) =
        ∑' n : ℤ, ((β / 2 : ℝ) : ℂ) * G n *
          Complex.exp (2 * Real.pi * Complex.I * ((β / 2 * ((m - n : ℤ) : ℝ) : ℝ) : ℂ) *
            (γ : ℂ)) := by
    dsimp only [φξ]
    have hth_real :
        (((jacobiThetaThree ((Real.pi * β * γ / 2 : ℝ) : ℂ)
          (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re : ℝ) : ℂ) =
        jacobiThetaThree ((Real.pi * β * γ / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2))) :=
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (jacobiThetaThree_im_eq_zero _ _))
    rw [periodizationPsi_tensorGaussian hσ hβ ξ γ, Complex.ofReal_mul, hth_real,
      jacobiThetaThree_apply, ← (Equiv.subLeft m).tsum_eq]
    simp only [Equiv.subLeft_apply]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [G, φξ]
    rw [l2Inner_translate_tensorGaussian hσ hβ ξ m n]
    have hpow_exp :
        ((Real.exp (-β ^ 2 / (8 * σ ^ 2)) : ℂ) ^ (m - n).natAbs ^ 2) =
          ((Real.exp (-β ^ 2 * ((m - n : ℤ) : ℝ) ^ 2 / (8 * σ ^ 2)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2
      have hnat_z : (((m - n).natAbs ^ 2 : ℕ) : ℤ) = (m - n) ^ 2 := by
        exact_mod_cast Int.natAbs_sq (m - n)
      have hnat : (((m - n).natAbs ^ 2 : ℕ) : ℝ) = ((m - n : ℤ) : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, hnat_z, Int.cast_pow]
      rw [hnat]; ring
    rw [hpow_exp]
    push_cast
    ring_nf
  have hpointwise (γ : ℝ) :
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (γ : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * ((β / 2 * m : ℝ) : ℂ) * (γ : ℂ)) *
            𝓕 φξ γ) =
        ∑' n : ℤ, G n *
          (Complex.exp (2 * Real.pi * Complex.I * ((t - (β / 2) * n : ℝ) : ℂ) * (γ : ℂ)) *
            𝓕 φξt γ) := by
    have hpsi_pos : 0 < Gabor.periodizationPsi φξ (β / 2) γ :=
      lt_of_lt_of_le (mul_pos (half_pos hβ) (tensorGaussianRieszLower_pos hσ hβ ξ))
        (periodizationPsi_tensorGaussian_bounds hσ hβ ξ γ).1
    have hpsi_ne : ((Gabor.periodizationPsi φξ (β / 2) γ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpsi_pos.ne'
    have hft_dual : 𝓕 φξt γ = ((β / 2 : ℝ) : ℂ) * 𝓕 φξ γ /
        ((Gabor.periodizationPsi φξ (β / 2) γ : ℝ) : ℂ) := by
      dsimp only [φξt, φξ]
      rw [fourier_dualTensorGaussian hσ hβ ξ γ, Gabor.dualMultiplier_apply,
        ite_eq_right (fun h0 ↦ absurd h0 hpsi_pos.ne')]
    have hfac :
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (γ : ℂ)) *
            (Complex.exp (-2 * Real.pi * Complex.I * ((β / 2 * m : ℝ) : ℂ) * (γ : ℂ)) *
              𝓕 φξ γ) =
          (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (γ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((β / 2 * m : ℝ) : ℂ) * (γ : ℂ)) *
            𝓕 φξ γ / ((Gabor.periodizationPsi φξ (β / 2) γ : ℝ) : ℂ)) *
            ((Gabor.periodizationPsi φξ (β / 2) γ : ℝ) : ℂ) := by
      rw [div_mul_cancel₀ _ hpsi_ne]; ring
    have hexp_comb (n : ℤ) :
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (γ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((β / 2 * m : ℝ) : ℂ) * (γ : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((β / 2 * ((m - n : ℤ) : ℝ) : ℝ) : ℂ) *
              (γ : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((t - (β / 2) * n : ℝ) : ℂ) * (γ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have halg (n : ℤ) :
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (γ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((β / 2 * m : ℝ) : ℂ) * (γ : ℂ)) *
          𝓕 φξ γ / ((Gabor.periodizationPsi φξ (β / 2) γ : ℝ) : ℂ) *
          (((β / 2 : ℝ) : ℂ) * G n *
            Complex.exp (2 * Real.pi * Complex.I * ((β / 2 * ((m - n : ℤ) : ℝ) : ℝ) : ℂ) *
              (γ : ℂ))) =
        G n * (Complex.exp (2 * Real.pi * Complex.I * ((t - (β / 2) * n : ℝ) : ℂ) * (γ : ℂ)) *
            (((β / 2 : ℝ) : ℂ) * 𝓕 φξ γ / ((Gabor.periodizationPsi φξ (β / 2) γ : ℝ) : ℂ))) := by
      rw [← hexp_comb n]; ring
    rw [hfac, hpsi_series γ, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hft_dual, ← hpsi_series γ]
    exact halg n
  have hG_summable : Summable fun n : ℤ ↦ ‖G n‖ := by
    have hgauss_sum : Summable fun n : ℤ ↦
        (σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
          Real.exp (-(β ^ 2 / (8 * σ ^ 2)) * ((m - n : ℤ) : ℝ) ^ 2) :=
      Summable.mul_left _ ((Equiv.subLeft m).summable_iff.mpr
        (summable_int_exp_neg_mul_sq (by positivity : 0 < β ^ 2 / (8 * σ ^ 2))))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgauss_sum
    dsimp only [G, φξ]
    rw [l2Inner_translate_tensorGaussian hσ hβ ξ m n, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    ring_nf; exact le_rfl
  let mθ0 : ℝ :=
    (jacobiThetaThree ((Real.pi / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re
  let Cφ : ℝ := Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) / mθ0
  have hft_dual_bound (γ : ℝ) :
      ‖𝓕 φξt γ‖ ≤ Cφ * Real.exp (-(Real.pi ^ 2 * σ ^ 2) * γ ^ 2) := by
    dsimp only [φξt]
    rw [fourier_dualTensorGaussian hσ hβ ξ γ, Gabor.dualMultiplier_apply]
    have hpsi_pos : 0 < Gabor.periodizationPsi φξ (β / 2) γ :=
      lt_of_lt_of_le (mul_pos (half_pos hβ) (tensorGaussianRieszLower_pos hσ hβ ξ))
        (periodizationPsi_tensorGaussian_bounds hσ hβ ξ γ).1
    rw [ite_eq_right (fun h0 ↦ absurd h0 hpsi_pos.ne')]
    have htheta_pos : 0 <
        (jacobiThetaThree ((Real.pi * β * γ / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re :=
      jacobiThetaThree_re_pos (Real.pi * β * γ / 2) (Real.exp_pos _)
        (Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity))
    have hmθ0 : 0 < mθ0 :=
      jacobiThetaThree_re_pos (Real.pi / 2) (Real.exp_pos _)
        (Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity))
    rw [fourier_tensorGaussian hσ ξ γ, periodizationPsi_tensorGaussian hσ hβ ξ γ,
      show -((Real.pi * γ * ξ : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi * γ * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_div, norm_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have htheta_ge : mθ0 ≤
        (jacobiThetaThree ((Real.pi * β * γ / 2 : ℝ) : ℂ) (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re :=
      jacobiThetaThree_pi_div_two_le (Real.pi * β * γ / 2) (Real.exp_pos _)
        (Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity))
    have hexp_rel :
        Real.exp (-ξ ^ 2 / (4 * σ ^ 2)) / Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) =
          Real.exp (ξ ^ 2 / (4 * σ ^ 2)) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc (β / 2) * (Real.sqrt Real.pi * σ * Real.exp (-ξ ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-Real.pi ^ 2 * σ ^ 2 * γ ^ 2)) /
          (σ * β * Real.sqrt Real.pi / (2 * Real.sqrt 2) * Real.exp (-ξ ^ 2 / (2 * σ ^ 2)) *
            (jacobiThetaThree ((Real.pi * β * γ / 2 : ℝ) : ℂ)
              (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re)
        = Real.sqrt 2 * (Real.exp (-ξ ^ 2 / (4 * σ ^ 2)) / Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) /
            (jacobiThetaThree ((Real.pi * β * γ / 2 : ℝ) : ℂ)
              (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re *
            Real.exp (-(Real.pi ^ 2 * σ ^ 2) * γ ^ 2) := by
          field_simp [hσ.ne', hβ.ne', Real.pi_ne_zero]
      _ = Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) /
            (jacobiThetaThree ((Real.pi * β * γ / 2 : ℝ) : ℂ)
              (Real.exp (-β ^ 2 / (8 * σ ^ 2)))).re *
            Real.exp (-(Real.pi ^ 2 * σ ^ 2) * γ ^ 2) := by rw [hexp_rel]
      _ ≤ Cφ * Real.exp (-(Real.pi ^ 2 * σ ^ 2) * γ ^ 2) := by dsimp only [Cφ]; gcongr
  have hint_ft : Integrable (𝓕 φξt) volume := by
    have hcont : Continuous (𝓕 φξt) :=
      (integrable_dualTensorGaussian hσ hβ ξ).continuous_fourier
    exact ((integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi ^ 2 * σ ^ 2)).const_mul Cφ).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall hft_dual_bound)
  have hint_term (n : ℤ) : Integrable (fun γ : ℝ ↦
      G n * (Complex.exp (2 * Real.pi * Complex.I * ((t - (β / 2) * n : ℝ) : ℂ) * (γ : ℂ)) *
        𝓕 φξt γ)) volume := by
    refine Integrable.const_mul ?_ (G n)
    have hcont_exp : Continuous fun γ : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ((t - (β / 2) * n : ℝ) : ℂ) * (γ : ℂ)) := by
      fun_prop
    refine hint_ft.norm.mono' (hcont_exp.mul
      (integrable_dualTensorGaussian hσ hβ ξ).continuous_fourier).aestronglyMeasurable
      (Eventually.of_forall fun γ ↦ ?_)
    rw [norm_mul, show 2 * Real.pi * Complex.I * ((t - (β / 2) * n : ℝ) : ℂ) * (γ : ℂ) =
      ((2 * Real.pi * (t - (β / 2) * n) * γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsum_int : Summable fun n : ℤ ↦
      ∫ γ : ℝ, ‖G n * (Complex.exp (2 * Real.pi * Complex.I *
        ((t - (β / 2) * n : ℝ) : ℂ) * (γ : ℂ)) * 𝓕 φξt γ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hG_summable.mul_right (∫ γ : ℝ, ‖𝓕 φξt γ‖))
    have heq : (fun γ : ℝ ↦ ‖G n * (Complex.exp (2 * Real.pi * Complex.I *
        ((t - (β / 2) * n : ℝ) : ℂ) * (γ : ℂ)) * 𝓕 φξt γ)‖) =
        fun γ : ℝ ↦ ‖G n‖ * ‖𝓕 φξt γ‖ := by
      funext γ
      rw [norm_mul, norm_mul,
        show 2 * Real.pi * Complex.I * ((t - (β / 2) * n : ℝ) : ℂ) * (γ : ℂ) =
          ((2 * Real.pi * (t - (β / 2) * n) * γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [heq, integral_const_mul]
  change φξ (t - (β / 2) * m) = ∑' n : ℤ, G n * φξt (t - (β / 2) * n)
  rw [hinv_m]
  simp_rw [hpointwise]
  rw [integral_tsum (fun n ↦ (hint_term n).aestronglyMeasurable)
    (lintegral_enorm_tsum_lt_top hint_term hsum_int)]
  refine tsum_congr fun n ↦ ?_
  rw [integral_const_mul]
  congr 1
  have hcont_dual : Continuous φξt := by
    dsimp only [φξt]
    have h1 : Continuous (𝓕⁻ (lambdaFun σ β)) :=
      (integrable_lambdaFun hσ hβ).continuous_fourierInv
    have h2 : Continuous fun u : ℝ ↦
        ((Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
          (𝓕⁻ (lambdaFun σ β)) (u - ξ / 2) := by fun_prop
    have hfn : dualTensorGaussian σ β ξ = fun u : ℝ ↦
        ((Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
          (𝓕⁻ (lambdaFun σ β)) (u - ξ / 2) :=
      funext fun u ↦ dualTensorGaussian_apply σ β ξ u
    rwa [hfn]
  have hpt_dual := congrFun
    (hcont_dual.fourierInv_fourier_eq (integrable_dualTensorGaussian hσ hβ ξ) hint_ft)
    (t - (β / 2) * n)
  rw [Real.fourierInv_eq'] at hpt_dual
  refine (integral_congr_ae (.of_forall fun γ ↦ ?_)).trans hpt_dual
  rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring

/-! ### Pointwise & Compactly Uniform Biorthogonal Expansions (Proposition 2.1, Eq. (12)–(13)) -/

private lemma l2Inner_shiftInfty_translate_tensorGaussian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (ξ : ℝ) {hFun : ℝ → ℂ} (d : ℤ → ℂ) (hd : ∃ M : ℝ, ∀ m : ℤ, ‖d m‖ ≤ M)
    (hh : ∀ t : ℝ, hFun t = ∑' m : ℤ,
      d m * tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * m))
    (n : ℤ) :
    l2Inner hFun
        (fun u : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (u - (β / 2) * n)) =
      ∑' m : ℤ, d m *
        l2Inner
          (fun u : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (u - (β / 2) * m))
          (fun u : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (u - (β / 2) * n)) := by
  obtain ⟨M, hM⟩ := hd
  let φξ : ℝ → ℂ := tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ
  have hfun_eq :
      (fun u : ℝ ↦ hFun u * star (φξ (u - (β / 2) * n))) =
        fun u : ℝ ↦ ∑' m : ℤ, d m * φξ (u - (β / 2) * m) * star (φξ (u - (β / 2) * n)) := by
    funext u; rw [hh u, ← tsum_mul_right]
  have hint_pair (m : ℤ) :
      Integrable (fun u : ℝ ↦ φξ (u - (β / 2) * m) * star (φξ (u - (β / 2) * n))) volume := by
    have hu2 : MemLp (fun u : ℝ ↦ φξ (u - (β / 2) * m)) 2 volume :=
      (memLp_two_tensorGaussian hσ ξ).comp_measurePreserving
        (measurePreserving_sub_right volume ((β / 2) * m))
    have hv2 : MemLp (fun u : ℝ ↦ star (φξ (u - (β / 2) * n))) 2 volume := by
      have h0 : MemLp (fun u : ℝ ↦ φξ (u - (β / 2) * n)) 2 volume :=
        (memLp_two_tensorGaussian hσ ξ).comp_measurePreserving
          (measurePreserving_sub_right volume ((β / 2) * n))
      exact h0.norm.mono' h0.aestronglyMeasurable.star
        (Eventually.of_forall fun u ↦ by rw [norm_star])
    exact hu2.integrable_mul hv2
  have hint_m (m : ℤ) :
      Integrable (fun u : ℝ ↦ d m * φξ (u - (β / 2) * m) * star (φξ (u - (β / 2) * n))) volume := by
    simpa only [mul_assoc] using (hint_pair m).const_mul (d m)
  have hsum_norm : Summable fun m : ℤ ↦
      ∫ u : ℝ, ‖d m * φξ (u - (β / 2) * m) * star (φξ (u - (β / 2) * n))‖ := by
    have hgauss_sum : Summable fun m : ℤ ↦
        M * (σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
          Real.exp (-(β ^ 2 / (8 * σ ^ 2)) * ((m - n : ℤ) : ℝ) ^ 2) :=
      Summable.mul_left _ ((Equiv.subRight n).summable_iff.mpr
        (summable_int_exp_neg_mul_sq (by positivity : 0 < β ^ 2 / (8 * σ ^ 2))))
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hgauss_sum
    have heq_pos (u : ℝ) :
        ‖d m * φξ (u - (β / 2) * m) * star (φξ (u - (β / 2) * n))‖ =
          ‖d m‖ * (φξ (u - (β / 2) * m) * star (φξ (u - (β / 2) * n))).re := by
      have hst : star (φξ (u - (β / 2) * n)) = ((φξ (u - (β / 2) * n)).re : ℂ) := by
        rw [Complex.star_def, Complex.conj_eq_iff_im.mpr (tensorGaussian_im_zero σ ξ _),
          tensorGaussian_eq_ofReal]
      dsimp only [φξ]
      rw [mul_assoc, norm_mul, tensorGaussian_eq_ofReal σ ξ (u - (β / 2) * m), hst,
        ← Complex.ofReal_mul, Complex.ofReal_re, tensorGaussian_real_mul_self,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp_rw [heq_pos, integral_const_mul]
    have hint_re :
        (∫ u : ℝ, (φξ (u - (β / 2) * m) * star (φξ (u - (β / 2) * n))).re) =
          (l2Inner (fun u : ℝ ↦ φξ (u - (β / 2) * m))
            (fun u : ℝ ↦ φξ (u - (β / 2) * n))).re := by
      have hre := congrArg RCLike.re
        (l2Inner_apply (fun u : ℝ ↦ φξ (u - (β / 2) * m)) (fun u : ℝ ↦ φξ (u - (β / 2) * n)))
      rw [← integral_re (hint_pair m)] at hre
      exact hre.symm
    rw [hint_re, l2Inner_translate_tensorGaussian hσ hβ ξ m n, Complex.ofReal_re]
    have hnn : 0 ≤ (σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
        Real.exp (-β ^ 2 * ((m - n : ℤ) : ℝ) ^ 2 / (8 * σ ^ 2)) := by positivity
    calc ‖d m‖ * ((σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
          Real.exp (-β ^ 2 * ((m - n : ℤ) : ℝ) ^ 2 / (8 * σ ^ 2)))
        ≤ M * ((σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
            Real.exp (-β ^ 2 * ((m - n : ℤ) : ℝ) ^ 2 / (8 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_right (hM m) hnn
      _ = M * (σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
            Real.exp (-(β ^ 2 / (8 * σ ^ 2)) * ((m - n : ℤ) : ℝ) ^ 2) := by ring_nf
  rw [l2Inner_apply, hfun_eq,
    integral_tsum (fun m ↦ (hint_m m).aestronglyMeasurable)
      (lintegral_enorm_tsum_lt_top hint_m hsum_norm)]
  refine tsum_congr fun m ↦ ?_
  simp_rw [mul_assoc]; rw [integral_const_mul, l2Inner_apply]

/-- Pointwise biorthogonal expansion for any `h ∈ V_{β/2}^∞(φ_ξ)` (Eq. (12)–(13)):
if `h(t) = ∑' m : ℤ, d m * φ_ξ(t - (β / 2) m)` with `d ∈ ℓ^∞(ℤ)`, then for all `t : ℝ`,
`h(t) = ∑' n : ℤ, l2Inner h (fun u ↦ φ_ξ(u - (β / 2) n)) * φ̃_ξ(t - (β / 2) n)`. -/
theorem biorthogonal_expansion_tensorGaussian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ξ : ℝ)
    {hFun : ℝ → ℂ} (d : ℤ → ℂ) (hd : ∃ M : ℝ, ∀ m : ℤ, ‖d m‖ ≤ M)
    (hh : ∀ t : ℝ, hFun t = ∑' m : ℤ,
      d m * tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * m))
    (t : ℝ) :
    hFun t = ∑' n : ℤ,
      l2Inner hFun
        (fun u : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (u - (β / 2) * n)) *
      dualTensorGaussian σ β ξ (t - (β / 2) * n) := by
  obtain ⟨M, hM⟩ := hd
  let φξ : ℝ → ℂ := tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ
  let φξt : ℝ → ℂ := dualTensorGaussian σ β ξ
  let G : ℤ → ℤ → ℂ := fun m n ↦
    l2Inner (fun u : ℝ ↦ φξ (u - (β / 2) * m)) (fun u : ℝ ↦ φξ (u - (β / 2) * n))
  have hinner_eq :
      (fun n : ℤ ↦
        l2Inner hFun (fun u : ℝ ↦ φξ (u - (β / 2) * n)) * φξt (t - (β / 2) * n)) =
      fun n : ℤ ↦ ∑' m : ℤ, d m * G m n * φξt (t - (β / 2) * n) := by
    funext n
    rw [l2Inner_shiftInfty_translate_tensorGaussian hσ hβ ξ d ⟨M, hM⟩ hh n, ← tsum_mul_right]
  rw [hinner_eq]
  have hprod_summable : Summable fun p : ℤ × ℤ ↦
      d p.1 * G p.1 p.2 * φξt (t - (β / 2) * p.2) := by
    rw [← summable_norm_iff]
    let f₁ : ℤ → ℝ := fun k ↦
      max M 0 * (σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
        Real.exp (-(β ^ 2 / (8 * σ ^ 2)) * (k : ℝ) ^ 2)
    let f₂ : ℤ → ℝ := fun n ↦ ‖φξt (t - (β / 2) * n)‖
    have hf₁ : Summable f₁ :=
      (summable_int_exp_neg_mul_sq (by positivity : 0 < β ^ 2 / (8 * σ ^ 2))).mul_left _
    have hf₂ : Summable f₂ :=
      (summable_and_tsum_norm_translate_dualTensorGaussian_le hσ hβ ξ t).1
    have hprod_f : Summable fun p : ℤ × ℤ ↦ f₁ p.1 * f₂ p.2 :=
      hf₁.mul_of_nonneg hf₂ (fun _ ↦ by dsimp only [f₁]; positivity) (fun _ ↦ norm_nonneg _)
    let shear : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p ↦ (p.1 - p.2, p.2)
        invFun := fun q ↦ (q.1 + q.2, q.2)
        left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
        right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp }
    have hg_sum : Summable fun p : ℤ × ℤ ↦ f₁ (p.1 - p.2) * f₂ p.2 :=
      shear.summable_iff.mpr hprod_f
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hg_sum
    rw [norm_mul, norm_mul]
    have hG_norm :
        ‖G p.1 p.2‖ =
          (σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
            Real.exp (-(β ^ 2 / (8 * σ ^ 2)) * ((p.1 - p.2 : ℤ) : ℝ) ^ 2) := by
      dsimp only [G, φξ]
      rw [l2Inner_translate_tensorGaussian hσ hβ ξ p.1 p.2, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      ring_nf
    rw [hG_norm]
    have hnn : 0 ≤ (σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
        Real.exp (-(β ^ 2 / (8 * σ ^ 2)) * ((p.1 - p.2 : ℤ) : ℝ) ^ 2) *
        ‖φξt (t - (β / 2) * p.2)‖ := by positivity
    have hMp : ‖d p.1‖ ≤ max M 0 := (hM p.1).trans (le_max_left M 0)
    calc ‖d p.1‖ * ((σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
          Real.exp (-(β ^ 2 / (8 * σ ^ 2)) * ((p.1 - p.2 : ℤ) : ℝ) ^ 2)) *
          ‖φξt (t - (β / 2) * p.2)‖
        = ‖d p.1‖ * ((σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
            Real.exp (-(β ^ 2 / (8 * σ ^ 2)) * ((p.1 - p.2 : ℤ) : ℝ) ^ 2) *
            ‖φξt (t - (β / 2) * p.2)‖) := by ring
      _ ≤ max M 0 * ((σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
            Real.exp (-(β ^ 2 / (8 * σ ^ 2)) * ((p.1 - p.2 : ℤ) : ℝ) ^ 2) *
            ‖φξt (t - (β / 2) * p.2)‖) := mul_le_mul_of_nonneg_right hMp hnn
      _ = f₁ (p.1 - p.2) * f₂ p.2 := by dsimp only [f₁, f₂]; ring
  rw [hprod_summable.prod_symm.tsum_comm.symm, hh t]
  refine tsum_congr fun m ↦ ?_
  have hexp_m := translate_tensorGaussian_eq_tsum_dual hσ hβ ξ m t
  dsimp only [G, φξ, φξt]
  simp_rw [mul_assoc]
  rw [hexp_m, ← tsum_mul_left]

/-- **Compactly uniform biorthogonal expansion in `V_{β/2}^∞(φ_ξ)`**: for any
`h ∈ V_{β/2}^∞(φ_ξ)` and any compact set `K ⊆ ℝ`, the biorthogonal partial sums converge
uniformly on `K` to `h`. -/
theorem tendstoUniformlyOn_biorthogonal_expansion_tensorGaussian {σ β : ℝ} (hσ : 0 < σ)
    (hβ : 0 < β) (ξ : ℝ) {hFun : ℝ → ℂ} (d : ℤ → ℂ) (hd : ∃ M : ℝ, ∀ m : ℤ, ‖d m‖ ≤ M)
    (hh : ∀ t : ℝ, hFun t = ∑' m : ℤ,
      d m * tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * m))
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun s : Finset ℤ ↦ fun t : ℝ ↦ ∑ n ∈ s,
        l2Inner hFun
          (fun u : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (u - (β / 2) * n)) *
        dualTensorGaussian σ β ξ (t - (β / 2) * n))
      hFun atTop K := by
  obtain ⟨M, hM⟩ := hd
  let M' : ℝ := max M 0
  have hM' : ∀ m : ℤ, ‖d m‖ ≤ M' := fun m ↦ (hM m).trans (le_max_left M 0)
  let φξ : ℝ → ℂ := tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ
  let φξt : ℝ → ℂ := dualTensorGaussian σ β ξ
  let C_G : ℝ := M' * (σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
    ∑' k : ℤ, Real.exp (-(β ^ 2 / (8 * σ ^ 2)) * (k : ℝ) ^ 2)
  have hcoeff_bound (n : ℤ) :
      ‖l2Inner hFun (fun u : ℝ ↦ φξ (u - (β / 2) * n))‖ ≤ C_G := by
    rw [l2Inner_shiftInfty_translate_tensorGaussian hσ hβ ξ d ⟨M, hM⟩ hh n]
    have hs_dom : Summable fun m : ℤ ↦
        M' * (σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
          Real.exp (-(β ^ 2 / (8 * σ ^ 2)) * ((m - n : ℤ) : ℝ) ^ 2) :=
      Summable.mul_left _ ((Equiv.subRight n).summable_iff.mpr
        (summable_int_exp_neg_mul_sq (by positivity : 0 < β ^ 2 / (8 * σ ^ 2))))
    have hterm (m : ℤ) :
        ‖d m * l2Inner (fun u : ℝ ↦ φξ (u - (β / 2) * m)) (fun u : ℝ ↦ φξ (u - (β / 2) * n))‖ ≤
          M' * (σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
            Real.exp (-(β ^ 2 / (8 * σ ^ 2)) * ((m - n : ℤ) : ℝ) ^ 2) := by
      dsimp only [φξ]
      rw [norm_mul, l2Inner_translate_tensorGaussian hσ hβ ξ m n, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hnn : 0 ≤ (σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
          Real.exp (-β ^ 2 * ((m - n : ℤ) : ℝ) ^ 2 / (8 * σ ^ 2)) := by positivity
      calc ‖d m‖ * ((σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
            Real.exp (-β ^ 2 * ((m - n : ℤ) : ℝ) ^ 2 / (8 * σ ^ 2)))
          ≤ M' * ((σ * Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-ξ ^ 2 / (2 * σ ^ 2))) *
              Real.exp (-β ^ 2 * ((m - n : ℤ) : ℝ) ^ 2 / (8 * σ ^ 2))) :=
            mul_le_mul_of_nonneg_right (hM' m) hnn
        _ = _ := by ring_nf
    refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
      hs_dom)).trans ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
        hs_dom).tsum_le_tsum hterm hs_dom |>.trans_eq ?_)
    rw [tsum_mul_left]
    congr 1
    exact (Equiv.subRight n).tsum_eq (fun k : ℤ ↦ Real.exp (-(β ^ 2 / (8 * σ ^ 2)) * (k : ℝ) ^ 2))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let R' : ℝ := max R 0
  have ht_bound {t : ℝ} (ht : t ∈ K) : |t - ξ / 2| ≤ R' + |ξ / 2| := by
    have htR : |t| ≤ R' := by
      have h1 : dist t 0 ≤ R := Metric.mem_closedBall.mp (hR ht)
      rw [Real.dist_eq, sub_zero] at h1
      exact h1.trans (le_max_left R 0)
    have htri := abs_add_le t (-(ξ / 2))
    rw [abs_neg, ← sub_eq_add_neg] at htri
    linarith
  let ν : ℝ := dualDecayRate σ β
  have hν : 0 < ν := dualDecayRate_pos hσ hβ
  let A_dom : ℝ := C_G * (Real.sqrt 2 * dualDecayConst σ β * Real.exp (ξ ^ 2 / (4 * σ ^ 2))) *
    Real.exp (ν * (R' + |ξ / 2|))
  let u_dom : ℤ → ℝ := fun n ↦ A_dom * Real.exp (-ν * ((β / 2) * |(n : ℝ)|))
  have hu_sum : Summable u_dom := by
    have hs0 := (summable_and_tsum_exp_neg_abs_sub_mul_le hν (half_pos hβ) 0).1
    refine (hs0.mul_left A_dom).congr fun n ↦ ?_
    dsimp only [u_dom]; rw [zero_sub, abs_neg, abs_mul, abs_of_pos (half_pos hβ)]
  have hdom : ∀ n : ℤ, ∀ t ∈ K,
      ‖l2Inner hFun (fun u : ℝ ↦ φξ (u - (β / 2) * n)) * φξt (t - (β / 2) * n)‖ ≤ u_dom n := by
    intro n t ht
    rw [norm_mul]
    have h1 := hcoeff_bound n
    have h2 : ‖φξt (t - (β / 2) * n)‖ ≤
        Real.sqrt 2 * dualDecayConst σ β * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-ν * |(t - ξ / 2) - (β / 2) * n|) := by
      have h := norm_dualTensorGaussian_le hσ hβ ξ (t - (β / 2) * n)
      rwa [show t - (β / 2) * (n : ℝ) - ξ / 2 = (t - ξ / 2) - (β / 2) * (n : ℝ) by ring] at h
    have htri : (β / 2) * |(n : ℝ)| - (R' + |ξ / 2|) ≤ |(t - ξ / 2) - (β / 2) * (n : ℝ)| := by
      have hsub := abs_add_le ((t - ξ / 2) - (β / 2) * (n : ℝ)) (-(t - ξ / 2))
      rw [show (t - ξ / 2) - (β / 2) * (n : ℝ) + -(t - ξ / 2) = -((β / 2) * (n : ℝ)) by ring,
        abs_neg, abs_neg, abs_mul, abs_of_pos (half_pos hβ)] at hsub
      linarith [ht_bound ht]
    have hexp :
        Real.exp (-ν * |(t - ξ / 2) - (β / 2) * (n : ℝ)|) ≤
          Real.exp (ν * (R' + |ξ / 2|)) * Real.exp (-ν * ((β / 2) * |(n : ℝ)|)) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
    have hC_G0 : 0 ≤ C_G := by
      dsimp only [C_G]
      exact mul_nonneg (mul_nonneg (le_max_right M 0) (by positivity))
        (tsum_nonneg fun _ ↦ Real.exp_nonneg _)
    have hpre0 : 0 ≤ Real.sqrt 2 * dualDecayConst σ β * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) := by
      have := dualDecayConst_pos hσ hβ; positivity
    calc ‖l2Inner hFun (fun u : ℝ ↦ φξ (u - (β / 2) * n))‖ * ‖φξt (t - (β / 2) * n)‖
        ≤ C_G * (Real.sqrt 2 * dualDecayConst σ β * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
            Real.exp (-ν * |(t - ξ / 2) - (β / 2) * n|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) hC_G0
      _ ≤ C_G * (Real.sqrt 2 * dualDecayConst σ β * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
            (Real.exp (ν * (R' + |ξ / 2|)) * Real.exp (-ν * ((β / 2) * |(n : ℝ)|)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hpre0) hC_G0
      _ = u_dom n := by dsimp only [u_dom, A_dom]; ring
  have hlim :
      (fun t : ℝ ↦ ∑' n : ℤ, l2Inner hFun (fun u : ℝ ↦ φξ (u - (β / 2) * n)) *
        φξt (t - (β / 2) * n)) = hFun :=
    funext fun t ↦ (biorthogonal_expansion_tensorGaussian hσ hβ ξ d ⟨M, hM⟩ hh t).symm
  simpa only [hlim] using tendstoUniformlyOn_tsum hu_sum hdom

/-- **Pointwise biorthogonal expansion in `V_β^∞(φ)` (Proposition 2.1)**:
for every `f ∈ V_β^∞(φ)` and every `t : ℝ`,
`f(t) = ∑' n : ℤ, l2Inner f (T_{β n} φ) * φ̃(t - β n)`. -/
theorem biorthogonal_expansion_gaussian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) (t : ℝ) :
    f t = ∑' n : ℤ,
      l2Inner f (fun u : ℝ ↦ (gaussianGen σ (u - β * n) : ℂ)) *
        dualGaussian σ β (t - β * n) := by
  rw [memShiftInvariantInfty_iff, memGenShiftInvariantInfty_iff] at hf
  obtain ⟨c, hc, _, hf_eq⟩ := hf
  obtain ⟨M, hM⟩ := memℓp_infty_iff.mp hc
  have hgen (u : ℝ) (n : ℤ) :
      tensorProd (fun s : ℝ ↦ (gaussianGen (Real.sqrt 2 * σ) s : ℂ)) 0
        (u - ((2 * β) / 2) * n) =
      (gaussianGen σ (u - β * n) : ℂ) := by
    rw [tensorProd_apply, Complex.star_def, Complex.conj_ofReal, gaussianGen_apply,
      gaussianGen_apply, gaussianGen_apply, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have harg : u - (2 * β) / 2 * (n : ℝ) - 0 = u - β * (n : ℝ) := by ring
    rw [harg]; field_simp [hσ.ne']; rw [hsq2]; ring
  have hdual (n : ℤ) :
      dualTensorGaussian (Real.sqrt 2 * σ) (2 * β) 0 (t - ((2 * β) / 2) * n) =
      dualGaussian σ β (t - β * n) := by
    rw [dualGaussian_apply, show (2 * β) / 2 = β by ring]
  have h := biorthogonal_expansion_tensorGaussian (hFun := f)
    (by positivity : 0 < Real.sqrt 2 * σ) (by positivity : 0 < 2 * β) 0 c
    ⟨M, fun m ↦ hM (Set.mem_range_self m)⟩
    (fun u ↦ by
      rw [hf_eq, shiftInvariantSeries_apply]
      exact tsum_congr fun m ↦ by rw [hgen u m]) t
  refine h.trans (tsum_congr fun n ↦ ?_)
  have hgen' :
      (fun u : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen (Real.sqrt 2 * σ) s : ℂ)) 0
        (u - ((2 * β) / 2) * n)) =
      fun u : ℝ ↦ (gaussianGen σ (u - β * n) : ℂ) := funext fun u ↦ hgen u n
  rw [hgen', hdual n]

/-- **Compactly uniform biorthogonal expansion in `V_β^∞(φ)` (Proposition 2.1)**:
for every `f ∈ V_β^∞(φ)` and every compact set `K ⊆ ℝ`,
`∑_{n ∈ s} l2Inner f (T_{β n} φ) * φ̃(· - β n)` converges uniformly on `K` to `f`. -/
theorem tendstoUniformlyOn_biorthogonal_expansion_gaussian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun s : Finset ℤ ↦ fun t : ℝ ↦ ∑ n ∈ s,
        l2Inner f (fun u : ℝ ↦ (gaussianGen σ (u - β * n) : ℂ)) *
          dualGaussian σ β (t - β * n))
      f atTop K := by
  rw [memShiftInvariantInfty_iff, memGenShiftInvariantInfty_iff] at hf
  obtain ⟨c, hc, _, hf_eq⟩ := hf
  obtain ⟨M, hM⟩ := memℓp_infty_iff.mp hc
  have hgen (u : ℝ) (n : ℤ) :
      tensorProd (fun s : ℝ ↦ (gaussianGen (Real.sqrt 2 * σ) s : ℂ)) 0
        (u - ((2 * β) / 2) * n) =
      (gaussianGen σ (u - β * n) : ℂ) := by
    rw [tensorProd_apply, Complex.star_def, Complex.conj_ofReal, gaussianGen_apply,
      gaussianGen_apply, gaussianGen_apply, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have harg : u - (2 * β) / 2 * (n : ℝ) - 0 = u - β * (n : ℝ) := by ring
    rw [harg]; field_simp [hσ.ne']; rw [hsq2]; ring
  have hdual (t' : ℝ) (n : ℤ) :
      dualTensorGaussian (Real.sqrt 2 * σ) (2 * β) 0 (t' - ((2 * β) / 2) * n) =
      dualGaussian σ β (t' - β * n) := by
    rw [dualGaussian_apply, show (2 * β) / 2 = β by ring]
  have h := tendstoUniformlyOn_biorthogonal_expansion_tensorGaussian (hFun := f)
    (by positivity : 0 < Real.sqrt 2 * σ) (by positivity : 0 < 2 * β) 0 c
    ⟨M, fun m ↦ hM (Set.mem_range_self m)⟩
    (fun u ↦ by
      rw [hf_eq, shiftInvariantSeries_apply]
      exact tsum_congr fun m ↦ by rw [hgen u m]) hK
  have hfn :
      (fun s : Finset ℤ ↦ fun t' : ℝ ↦ ∑ n ∈ s,
        l2Inner f (fun u : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen (Real.sqrt 2 * σ) s : ℂ)) 0
          (u - ((2 * β) / 2) * n)) *
          dualTensorGaussian (Real.sqrt 2 * σ) (2 * β) 0 (t' - ((2 * β) / 2) * n)) =
      fun s : Finset ℤ ↦ fun t' : ℝ ↦ ∑ n ∈ s,
        l2Inner f (fun u : ℝ ↦ (gaussianGen σ (u - β * n) : ℂ)) *
          dualGaussian σ β (t' - β * n) := by
    funext s t'
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hgen' :
        (fun u : ℝ ↦ tensorProd (fun s : ℝ ↦ (gaussianGen (Real.sqrt 2 * σ) s : ℂ)) 0
          (u - ((2 * β) / 2) * n)) =
        fun u : ℝ ↦ (gaussianGen σ (u - β * n) : ℂ) := funext fun u ↦ hgen u n
    rw [hgen', hdual t' n]
  rwa [hfn] at h

end Papers.arxiv_2605_07842
