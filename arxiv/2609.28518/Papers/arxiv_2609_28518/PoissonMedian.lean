module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura,
"Cutoff on non-negatively curved chains without symmetric support condition",
arXiv:2609.28518 (v1), https://arxiv.org/abs/2609.28518v1.
Original paper copyright (c) 2026 Kazuki Okamura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Poisson.Basic

import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Poisson Median Lower Bound

This module establishes the Poisson median tail inequality: for every `D : ℕ` and mean `μ ≥ D`,
the upper tail probability of a Poisson distribution with mean `μ` at threshold `D` strictly
exceeds `1 / 2`. Equivalently, the regularized lower incomplete Gamma function at integer shape
`D ≥ 1` and argument `μ ≥ D` strictly exceeds `1 / 2`, and the partial Poisson sum over
`Finset.range D` is strictly less than `1 / 2`.

The proof follows the change-of-variables calculus argument comparing the lower incomplete Gamma
integral on `(0, D)` and the upper tail integral on `(D, ∞)` via `s = D * exp (-u)` and
`s = D * exp u`, using `exp (-u) + u < exp u - u` for `u > 0`.

## Main declarations

* `Papers.arxiv_2609_28518.hasSum_poisson_pmf`: for every real `μ`, the formal Poisson weights
  `exp (-μ) * (μ ^ j / j!)` sum to `1`.
* `Papers.arxiv_2609_28518.sum_range_poisson_lt_one_half`: for `1 ≤ D` and `(D : ℝ) ≤ μ`, the
  partial Poisson sum over `Finset.range D` is strictly less than `1 / 2`.
* `Papers.arxiv_2609_28518.sum_range_poisson_lt_one_half_of_le`: unconditional version for all
  `D : ℕ` and `(D : ℝ) ≤ μ`.
* `Papers.arxiv_2609_28518.one_half_lt_tsum_poisson_ge`: for all `D : ℕ` and `(D : ℝ) ≤ μ`, the
  tail series `∑' j, if D ≤ j then Real.exp (-μ) * (μ ^ j / j!) else 0` strictly exceeds `1 / 2`.
* `Papers.arxiv_2609_28518.poissonMeasure_Ici_gt_one_half`: for all `D : ℕ` and `r : ℝ≥0` with
  `(D : ℝ) ≤ (r : ℝ)`, `(1 / 2 : ℝ) < (poissonMeasure r).real (Set.Ici D)`.
* `Papers.arxiv_2609_28518.one_half_lt_measureReal_le_of_poisson`,
  `Papers.arxiv_2609_28518.ofReal_one_half_lt_measure_le_of_poisson`,
  `Papers.arxiv_2609_28518.poisson_median_gt_half`: random-variable formulations for a Poisson
  random variable `N` with `HasLaw N (poissonMeasure r) P`.

## Source correspondence

* `cutoff_asym_arXiv-v1.tex`, Section 2.1 (lines 374–396),
  `\label{lem:poisson-median}`: `poisson_median_gt_half`,
  `one_half_lt_measureReal_le_of_poisson`, `ofReal_one_half_lt_measure_le_of_poisson`,
  `poissonMeasure_Ici_gt_one_half`, `sum_range_poisson_lt_one_half`,
  `one_half_lt_tsum_poisson_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28518

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Nat ENNReal

private lemma exp_neg_add_lt_exp_sub {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) + u < Real.exp u - u := by
  let h : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hderiv : ∀ t : ℝ, HasDerivAt h (Real.exp t + Real.exp (-t) - 2) t := fun t ↦ by
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hmono : StrictMonoOn h (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun t ht ↦ ?_
    · exact ((Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).sub
        (continuous_const.mul continuous_id)).continuousOn
    · rw [interior_Ici, mem_Ioi] at ht
      rw [(hderiv t).deriv]
      have hsq : Real.exp t + Real.exp (-t) - 2 =
          (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := by
        have he1 : Real.exp (t / 2) ^ 2 = Real.exp t := by
          rw [sq, ← Real.exp_add, add_halves]
        have he2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by
          rw [sq, ← Real.exp_add]
          ring_nf
        have he3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [sub_sq, he1, he2, mul_assoc, he3, mul_one]
        ring
      rw [hsq]
      refine sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr ?_))
      linarith
  have hlt := hmono (mem_Ici.mpr le_rfl) hu.le hu
  have h0 : h 0 = 0 := by simp [h]
  dsimp only [h] at hlt
  linarith

private lemma gammaKernel_integrand_neg_exp {d : ℝ} (hd : 0 < d) (u : ℝ) :
    (d * Real.exp (-u)) *
        ((d * Real.exp (-u)) ^ (d - 1) * Real.exp (-(d * Real.exp (-u)))) =
      d ^ d * Real.exp (-(d * (Real.exp (-u) + u))) := by
  have hpos : 0 < d * Real.exp (-u) := mul_pos hd (Real.exp_pos _)
  calc
    (d * Real.exp (-u)) *
        ((d * Real.exp (-u)) ^ (d - 1) * Real.exp (-(d * Real.exp (-u))))
      = ((d * Real.exp (-u)) ^ (1 : ℝ) * (d * Real.exp (-u)) ^ (d - 1)) *
          Real.exp (-(d * Real.exp (-u))) := by
        rw [Real.rpow_one]; ring
    _ = (d * Real.exp (-u)) ^ d * Real.exp (-(d * Real.exp (-u))) := by
        rw [← Real.rpow_add hpos, add_sub_cancel]
    _ = d ^ d * (Real.exp (-u)) ^ d * Real.exp (-(d * Real.exp (-u))) := by
        rw [Real.mul_rpow hd.le (Real.exp_pos _).le]
    _ = d ^ d * (Real.exp (-u * d) * Real.exp (-(d * Real.exp (-u)))) := by
        rw [← Real.exp_mul]; ring
    _ = d ^ d * Real.exp (-(d * (Real.exp (-u) + u))) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma gammaKernel_integrand_pos_exp {d : ℝ} (hd : 0 < d) (u : ℝ) :
    (d * Real.exp u) *
        ((d * Real.exp u) ^ (d - 1) * Real.exp (-(d * Real.exp u))) =
      d ^ d * Real.exp (-(d * (Real.exp u - u))) := by
  have hpos : 0 < d * Real.exp u := mul_pos hd (Real.exp_pos _)
  calc
    (d * Real.exp u) *
        ((d * Real.exp u) ^ (d - 1) * Real.exp (-(d * Real.exp u)))
      = ((d * Real.exp u) ^ (1 : ℝ) * (d * Real.exp u) ^ (d - 1)) *
          Real.exp (-(d * Real.exp u)) := by
        rw [Real.rpow_one]; ring
    _ = (d * Real.exp u) ^ d * Real.exp (-(d * Real.exp u)) := by
        rw [← Real.rpow_add hpos, add_sub_cancel]
    _ = d ^ d * (Real.exp u) ^ d * Real.exp (-(d * Real.exp u)) := by
        rw [Real.mul_rpow hd.le (Real.exp_pos _).le]
    _ = d ^ d * (Real.exp (u * d) * Real.exp (-(d * Real.exp u))) := by
        rw [← Real.exp_mul]; ring
    _ = d ^ d * Real.exp (-(d * (Real.exp u - u))) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma image_mul_exp_neg_Ioi {d : ℝ} (hd : 0 < d) :
    (fun u : ℝ ↦ d * Real.exp (-u)) '' Ioi 0 = Ioo 0 d := by
  ext s
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hexp : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
    exact ⟨mul_pos hd (Real.exp_pos _), by nlinarith⟩
  · rintro ⟨hs0, hsd⟩
    refine ⟨-Real.log (s / d), ?_, ?_⟩
    · rw [neg_pos]
      exact Real.log_neg (div_pos hs0 hd) ((div_lt_one hd).2 hsd)
    · rw [neg_neg, Real.exp_log (div_pos hs0 hd), mul_div_cancel₀ _ hd.ne']

private lemma image_mul_exp_Ioi {d : ℝ} (hd : 0 < d) :
    (fun u : ℝ ↦ d * Real.exp u) '' Ioi 0 = Ioi d := by
  ext s
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hexp : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
    nlinarith
  · intro hsd
    refine ⟨Real.log (s / d), ?_, ?_⟩
    · exact Real.log_pos ((one_lt_div hd).mpr hsd)
    · rw [Real.exp_log (div_pos (hd.trans hsd) hd), mul_div_cancel₀ _ hd.ne']

private lemma integral_Ioi_lt_integral_Ioc_gammaKernel {d : ℝ} (hd : 0 < d) :
    ∫ s in Ioi d, s ^ (d - 1) * Real.exp (-s) <
      ∫ s in Ioc 0 d, s ^ (d - 1) * Real.exp (-s) := by
  let g : ℝ → ℝ := fun s ↦ s ^ (d - 1) * Real.exp (-s)
  have hint0 : IntegrableOn g (Ioi 0) :=
    (Real.GammaIntegral_convergent hd).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
  have hint_lo : IntegrableOn g (Ioo 0 d) := hint0.mono_set Ioo_subset_Ioi_self
  have hint_hi : IntegrableOn g (Ioi d) := hint0.mono_set (Ioi_subset_Ioi hd.le)
  let φ₁ : ℝ → ℝ := fun u ↦ d * Real.exp (-u)
  let φ₁' : ℝ → ℝ := fun u ↦ -(d * Real.exp (-u))
  have hderiv₁ : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ₁ (φ₁' u) (Ioi 0) u := fun u _ ↦
    ((((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).const_mul
      d).hasDerivWithinAt).congr_deriv (by simp [φ₁'])
  have hinj₁ : InjOn φ₁ (Ioi 0) := fun u _ v _ huv ↦
    neg_inj.mp (Real.exp_injective (mul_left_cancel₀ hd.ne' huv))
  have himg₁ := image_mul_exp_neg_Ioi hd
  have hint₁_mul : IntegrableOn
      (fun u ↦ d ^ d * Real.exp (-(d * (Real.exp (-u) + u)))) (Ioi 0) := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hderiv₁ hinj₁ g).mp (himg₁ ▸ hint_lo)
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only [φ₁, φ₁']
    rw [smul_eq_mul, abs_neg, abs_of_pos (mul_pos hd (Real.exp_pos _)),
      gammaKernel_integrand_neg_exp hd u]
  have hd_pow_pos : 0 < d ^ d := Real.rpow_pos_of_pos hd d
  have hint₁ : IntegrableOn (fun u ↦ Real.exp (-(d * (Real.exp (-u) + u)))) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hint₁_mul.const_mul (d ^ d)⁻¹) (fun u _ ↦ ?_) measurableSet_Ioi
    rw [← mul_assoc, inv_mul_cancel₀ hd_pow_pos.ne', one_mul]
  have heq₁ : ∫ s in Ioo 0 d, g s =
      d ^ d * ∫ u in Ioi 0, Real.exp (-(d * (Real.exp (-u) + u))) := by
    rw [← himg₁, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv₁ hinj₁ g,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [φ₁, φ₁']
    rw [smul_eq_mul, abs_neg, abs_of_pos (mul_pos hd (Real.exp_pos _)),
      gammaKernel_integrand_neg_exp hd u]
  let φ₂ : ℝ → ℝ := fun u ↦ d * Real.exp u
  have hderiv₂ : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ₂ (φ₂ u) (Ioi 0) u := fun u _ ↦
    ((Real.hasDerivAt_exp u).const_mul d).hasDerivWithinAt
  have hinj₂ : InjOn φ₂ (Ioi 0) := fun u _ v _ huv ↦
    Real.exp_injective (mul_left_cancel₀ hd.ne' huv)
  have himg₂ := image_mul_exp_Ioi hd
  have hint₂_mul : IntegrableOn
      (fun u ↦ d ^ d * Real.exp (-(d * (Real.exp u - u)))) (Ioi 0) := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hderiv₂ hinj₂ g).mp (himg₂ ▸ hint_hi)
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only [φ₂]
    rw [smul_eq_mul, abs_of_pos (mul_pos hd (Real.exp_pos _)),
      gammaKernel_integrand_pos_exp hd u]
  have hint₂ : IntegrableOn (fun u ↦ Real.exp (-(d * (Real.exp u - u)))) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hint₂_mul.const_mul (d ^ d)⁻¹) (fun u _ ↦ ?_) measurableSet_Ioi
    rw [← mul_assoc, inv_mul_cancel₀ hd_pow_pos.ne', one_mul]
  have heq₂ : ∫ s in Ioi d, g s =
      d ^ d * ∫ u in Ioi 0, Real.exp (-(d * (Real.exp u - u))) := by
    rw [← himg₂, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv₂ hinj₂ g,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [φ₂]
    rw [smul_eq_mul, abs_of_pos (mul_pos hd (Real.exp_pos _)),
      gammaKernel_integrand_pos_exp hd u]
  let f₁ : ℝ → ℝ := fun u ↦ Real.exp (-(d * (Real.exp (-u) + u)))
  let f₂ : ℝ → ℝ := fun u ↦ Real.exp (-(d * (Real.exp u - u)))
  have hdiff_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < f₁ u - f₂ u := fun u hu ↦ by
    refine sub_pos.mpr (Real.exp_lt_exp.mpr ?_)
    exact neg_lt_neg (mul_lt_mul_of_pos_left (exp_neg_add_lt_exp_sub hu) hd)
  have hint_pos : 0 < ∫ u in Ioi 0, (f₁ u - f₂ u) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint₁.sub hint₂)).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (hdiff_pos u hu).le
    · have hsup : Function.support (f₁ - f₂) ∩ Ioi 0 = Ioi 0 :=
        Set.ext fun u ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hdiff_pos u h).ne', h⟩⟩
      change 0 < volume (Function.support (f₁ - f₂) ∩ Ioi 0)
      rw [hsup, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
  rw [integral_sub hint₁ hint₂] at hint_pos
  have hlt_u : ∫ u in Ioi 0, f₂ u < ∫ u in Ioi 0, f₁ u := sub_pos.mp hint_pos
  rw [integral_Ioc_eq_integral_Ioo]
  change ∫ s in Ioi d, g s < ∫ s in Ioo 0 d, g s
  rw [heq₁, heq₂]
  exact mul_lt_mul_of_pos_left hlt_u hd_pow_pos

private lemma one_half_lt_regularizedGamma_self {D : ℕ} (hD : 1 ≤ D) :
    (1 / 2 : ℝ) < TauCeti.regularizedGamma (D : ℝ) (D : ℝ) := by
  have hd : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let g : ℝ → ℝ := fun s ↦ s ^ ((D : ℝ) - 1) * Real.exp (-s)
  have hint0 : IntegrableOn g (Ioi 0) :=
    (Real.GammaIntegral_convergent hd).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
  have hGamma_eq : Real.Gamma (D : ℝ) = ∫ s in Ioi 0, g s := by
    rw [Real.Gamma_eq_integral hd]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  have hsplit : Real.Gamma (D : ℝ) =
      (∫ s in Ioc 0 (D : ℝ), g s) + (∫ s in Ioi (D : ℝ), g s) := by
    rw [hGamma_eq, ← Ioc_union_Ioi_eq_Ioi hd.le, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint0.mono_set Ioc_subset_Ioi_self)
      (hint0.mono_set (Ioi_subset_Ioi hd.le))]
  have hlow : TauCeti.lowerIncompleteGamma (D : ℝ) (D : ℝ) =
      ∫ s in Ioc 0 (D : ℝ), g s := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hd.le,
      intervalIntegral.integral_of_le hd.le]
  have hlt := integral_Ioi_lt_integral_Ioc_gammaKernel hd
  have hGpos : 0 < Real.Gamma (D : ℝ) := Real.Gamma_pos_of_pos hd
  rw [TauCeti.regularizedGamma_eq_div, div_lt_div_iff₀ (by norm_num) hGpos, hlow, hsplit]
  linarith [show ∫ s in Ioi (D : ℝ), g s < ∫ s in Ioc 0 (D : ℝ), g s from hlt]

private lemma one_half_lt_regularizedGamma_natCast {D : ℕ} (hD : 1 ≤ D) {μ : ℝ}
    (hμ : (D : ℝ) ≤ μ) :
    (1 / 2 : ℝ) < TauCeti.regularizedGamma (D : ℝ) μ :=
  (one_half_lt_regularizedGamma_self hD).trans_le (TauCeti.regularizedGamma_monotone (D : ℝ) hμ)

/-- For every real parameter `μ : ℝ`, the Poisson probability weights
`j ↦ Real.exp (-μ) * (μ ^ j / j!)` have sum `1`. -/
theorem hasSum_poisson_pmf (μ : ℝ) :
    HasSum (fun j : ℕ ↦ Real.exp (-μ) * (μ ^ j / (j.factorial : ℝ))) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp μ).mul_left (Real.exp (-μ)) using 1
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- For `1 ≤ D` and `(D : ℝ) ≤ μ`, the partial Poisson sum over `Finset.range D` is strictly
less than `1 / 2`. -/
theorem sum_range_poisson_lt_one_half {D : ℕ} (hD : 1 ≤ D) {μ : ℝ} (hμ : (D : ℝ) ≤ μ) :
    ∑ j ∈ Finset.range D, Real.exp (-μ) * (μ ^ j / (j.factorial : ℝ)) < 1 / 2 := by
  have hμ0 : 0 ≤ μ := (Nat.cast_nonneg D).trans hμ
  have hreg := one_half_lt_regularizedGamma_natCast hD hμ
  rw [TauCeti.regularizedGamma_natCast (Nat.ne_of_gt hD) hμ0, Finset.mul_sum] at hreg
  linarith

/-- For every `D : ℕ` (including `D = 0`) and `(D : ℝ) ≤ μ`, the partial Poisson sum over
`Finset.range D` is strictly less than `1 / 2`. -/
theorem sum_range_poisson_lt_one_half_of_le (D : ℕ) {μ : ℝ} (hμ : (D : ℝ) ≤ μ) :
    ∑ j ∈ Finset.range D, Real.exp (-μ) * (μ ^ j / (j.factorial : ℝ)) < 1 / 2 := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · exact sum_range_poisson_lt_one_half hD hμ

/-- For every `D : ℕ` and `(D : ℝ) ≤ μ`, the Poisson upper-tail series starting at `D` strictly
exceeds `1 / 2`. -/
theorem one_half_lt_tsum_poisson_ge (D : ℕ) {μ : ℝ} (hμ : (D : ℝ) ≤ μ) :
    1 / 2 < ∑' j : ℕ, if D ≤ j then Real.exp (-μ) * (μ ^ j / (j.factorial : ℝ)) else 0 := by
  let f : ℕ → ℝ := fun j ↦ Real.exp (-μ) * (μ ^ j / (j.factorial : ℝ))
  have hsum : HasSum f 1 := hasSum_poisson_pmf μ
  have hsplit := hsum.summable.sum_add_tsum_compl (s := Finset.range D)
  rw [hsum.tsum_eq] at hsplit
  have htail : ∑' j : ↥((Finset.range D : Set ℕ)ᶜ), f j =
      ∑' j : ℕ, if D ≤ j then f j else 0 := by
    rw [tsum_subtype ((Finset.range D : Set ℕ)ᶜ) f]
    refine tsum_congr fun j ↦ ?_
    rw [indicator_apply]
    simp only [mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt]
  rw [htail] at hsplit
  linarith [sum_range_poisson_lt_one_half_of_le D hμ]

/-- For every `D : ℕ` and rate `r : ℝ≥0` with `(D : ℝ) ≤ (r : ℝ)`, the Poisson measure assigns
mass strictly greater than `1 / 2` to `Set.Ici D`. -/
theorem poissonMeasure_Ici_gt_one_half (D : ℕ) {r : ℝ≥0} (hr : (D : ℝ) ≤ (r : ℝ)) :
    (1 / 2 : ℝ) < (poissonMeasure r).real (Set.Ici D) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · rw [show Ici (0 : ℕ) = univ by ext; simp, probReal_univ]
    norm_num
  · have hset : Set.Ici D = {k : ℕ | D - 1 < k} := by
      ext k
      simp only [mem_Ici, mem_ofPred_eq]
      omega
    rw [hset, TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma r (D - 1),
      ← Nat.cast_add_one, Nat.sub_add_cancel hD]
    exact one_half_lt_regularizedGamma_natCast hD hr

/-- A Poisson random variable `N` with mean `r` satisfies `(1 / 2 : ℝ) < P.real {ω | D ≤ N ω}`
whenever `(D : ℝ) ≤ (r : ℝ)`. -/
theorem one_half_lt_measureReal_le_of_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : ℝ≥0} {N : Ω → ℕ}
    (hN : HasLaw N (poissonMeasure r) P) (D : ℕ) (hr : (D : ℝ) ≤ (r : ℝ)) :
    (1 / 2 : ℝ) < P.real {ω | D ≤ N ω} := by
  rw [hN.measureReal_eq (p := fun k : ℕ ↦ D ≤ k) .of_discrete]
  simpa only [Ici_def] using poissonMeasure_Ici_gt_one_half D hr

/-- `ENNReal`-valued Poisson median bound: a Poisson random variable `N` with mean `r` satisfies
`ENNReal.ofReal (1 / 2) < P {ω | D ≤ N ω}` whenever `(D : ℝ) ≤ (r : ℝ)`. -/
theorem ofReal_one_half_lt_measure_le_of_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {r : ℝ≥0} {N : Ω → ℕ}
    (hN : HasLaw N (poissonMeasure r) P) (D : ℕ) (hr : (D : ℝ) ≤ (r : ℝ)) :
    ENNReal.ofReal (1 / 2) < P {ω | D ≤ N ω} := by
  have hreal := one_half_lt_measureReal_le_of_poisson hN D hr
  rw [measureReal_def] at hreal
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (measure_ne_top P _)).mpr hreal

/-- Positive-threshold form of the Poisson median inequality: for `1 ≤ D`, `r : ℝ≥0` with
`(D : ℝ) ≤ (r : ℝ)`, and a random variable `N` with `HasLaw N (poissonMeasure r) P`,
`(1 / 2 : ℝ) < P.real {ω | D ≤ N ω}`. -/
theorem poisson_median_gt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (D : ℕ) (hD1 : 1 ≤ D) {r : ℝ≥0} (hr : (D : ℝ) ≤ (r : ℝ))
    {N : Ω → ℕ} (hN : HasLaw N (poissonMeasure r) P) :
    (1 / 2 : ℝ) < P.real {ω | D ≤ N ω} := by
  rw [hN.measureReal_eq (p := fun k : ℕ ↦ D ≤ k) .of_discrete]
  have hset : {k : ℕ | D ≤ k} = {k : ℕ | D - 1 < k} := by
    ext k
    simp only [mem_ofPred_eq]
    omega
  rw [hset, TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma r (D - 1),
    ← Nat.cast_add_one, Nat.sub_add_cancel hD1]
  exact one_half_lt_regularizedGamma_natCast hD1 hr

end Papers.arxiv_2609_28518

end
