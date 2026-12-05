module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import Papers.arxiv_2607_05928.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Nonexistence and Sharpness for the Reversed Herbst Euler–Lagrange System

This module proves Ziemer's ball-average kernel estimate for weakly singular Riesz-type kernels,
the nonexistence of positive $L_{\mathrm{loc}}^\infty(\mathbb{R}^n \setminus \{0\})$ solutions
to the reversed Herbst Euler–Lagrange integral system in the sub-dimensional regime $\beta < n$
under sharp exponent hypotheses, and a compiling one-dimensional homogeneous power-law
counterexample when $0 < \beta < n$, $p_1 \le 0$, and $p_2 \ge 2$. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.05928».ziemer_ball_average_rpow_bound`: uniform ball-average upper bound
  for `‖x - y‖ ^ (β - n)` on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`, `0 < β < n`).
- `Papers.«arxiv-2607.05928».no_pos_sol_reversed_el_of_beta_lt_n`: nonexistence of positive
  $L_{\mathrm{loc}}^\infty(\mathbb{R}^n \setminus \{0\})$ solutions when either `β ≤ 0` and
  `0 < max p₁ p₂`, or `β < n` and `0 < p₁ ∨ (0 < p₂ ∧ p₂ < 2)`.
- `Papers.«arxiv-2607.05928».no_pos_sol_reversed_el_of_beta_lt_n_of_gt_one`: nonexistence
  corollary for Euler–Lagrange exponents `1 < p₁` when `β < n`.
- `Papers.«arxiv-2607.05928».exists_pos_sol_reversed_el_beta_lt_n_counterexample`: explicit
  homogeneous power-law solution on `EuclideanSpace ℝ (Fin 1)` for `β = 1 / 3 < 1`, `p₁ = -3`,
  and `p₂ = 5`.

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Ziemer ball-average estimate `\eqref{a1}` (`L967-975`, citing W. P. Ziemer, *Weakly
    Differentiable Functions*, Springer, 1989, Lemma 3.11.3): `ziemer_ball_average_rpow_bound`.
  - Theorem 1.3 (`\label{Rth5}`, `L404-407`) and Section 4 (`L949-1003`, `\eqref{a1}`–`\eqref{a3}`):
    `no_pos_sol_reversed_el_of_beta_lt_n`, `no_pos_sol_reversed_el_of_beta_lt_n_of_gt_one`.

## Formalization notes

In `arXiv:2607.05928v1`, Theorem 1.3 (`\label{Rth5}`, `L404-407`) states nonexistence for
`β < n` and `max {p₁, p₂} > 0`, whereas the proof in Section 4 (`L978-1000`) uses `p₁ > 0`
in Case 2 (`0 < β < n`). When `0 < β < n`, `p₁ ≤ 0`, and `p₂ ≥ 2`, positive solutions can exist:
`exists_pos_sol_reversed_el_beta_lt_n_counterexample` exhibits a smooth radial power-law solution
on `ℝ¹ \ {0}` with `β = 1 / 3`, `p₁ = -3`, `p₂ = 5`. Nonexistence holds unconditionally for
`(β ≤ 0 ∧ 0 < max p₁ p₂) ∨ (β < n ∧ (0 < p₁ ∨ (0 < p₂ ∧ p₂ < 2)))`, and in particular for all
Euler–Lagrange exponents `p₁ = 1 / (1 - q') > 1` (`q' ∈ (0, 1)`). See
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

/-! ### Part 1: Ziemer's ball-average kernel bound -/

section ZiemerKernel

private lemma finrank_euclidean_fin (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
  simp

private lemma norm_euclidean_single {n : ℕ} (i : Fin n) (a : ℝ) :
    ‖EuclideanSpace.single i a‖ = |a| := by
  have hsq : ‖EuclideanSpace.single i a‖ ^ 2 = |a| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp only [PiLp.single_apply, ↓reduceIte, RCLike.conj_to_real, sq_abs]
    ring
  have h1 : ‖EuclideanSpace.single i a‖ = √(|a| ^ 2) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [h1, Real.sqrt_sq (abs_nonneg _)]

private lemma setLIntegral_image_of_map_eq {α β : Type*} [MeasureSpace α]
    [MeasureSpace β] {μ : Measure α} {ν : Measure β} {g : α → β}
    (hg : MeasurableEmbedding g) (hmap : ν = μ.map g) {s : Set α}
    (hs : MeasurableSet s) (f : β → ℝ≥0∞) :
    ∫⁻ y in g '' s, f y ∂ν = ∫⁻ x in s, f (g x) ∂μ := by
  rw [hmap, ← lintegral_indicator (hg.measurableSet_image.2 hs), hg.lintegral_map,
    ← lintegral_indicator hs]
  exact lintegral_congr fun x ↦ by simp [Set.indicator_image hg.injective]; rfl

private lemma unit_ball_volume_pos_and_lt_top (n : ℕ) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) ∧
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) < ⊤ :=
  ⟨isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩, measure_ball_lt_top⟩

private lemma lintegral_ball_affine_scale {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ : 0 < δ) (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (volume (ball x₀ δ))⁻¹ * ∫⁻ x in ball x₀ δ, f x =
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ∫⁻ ξ in ball (0 : EuclideanSpace ℝ (Fin n)) 1, f (x₀ + δ • ξ) := by
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun ξ ↦ x₀ + δ • ξ
  have hφ_emb : MeasurableEmbedding φ :=
    (Homeomorph.addLeft x₀).measurableEmbedding.comp
      (Homeomorph.smulOfNeZero δ hδ.ne').measurableEmbedding
  have hφ_img : φ '' ball (0 : EuclideanSpace ℝ (Fin n)) 1 = ball x₀ δ := by
    ext x
    simp only [φ, mem_image, mem_ball, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
      have hmul : δ * ‖ξ‖ < δ * 1 := mul_lt_mul_of_pos_left hξ hδ
      linarith
    · intro hx
      refine ⟨δ⁻¹ • (x - x₀), ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le), inv_mul_lt_iff₀ hδ]
        linarith
      · rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_sub_cancel]
  have hmap_smul :
      (volume : Measure (EuclideanSpace ℝ (Fin n))).map (fun ξ ↦ δ • ξ) =
        ENNReal.ofReal |(δ ^ n)⁻¹| • volume := by
    simpa [finrank_euclidean_fin n] using
      (Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hδ.ne')
  have hmap_φ : (volume : Measure (EuclideanSpace ℝ (Fin n))).map φ =
      ENNReal.ofReal |(δ ^ n)⁻¹| • volume := by
    have hcomp : φ = (fun z ↦ x₀ + z) ∘ (fun ξ ↦ δ • ξ) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul δ),
      hmap_smul, Measure.map_smul _ (measurable_const_add x₀).aemeasurable,
      map_add_left_eq_self]
  have hδn_pos : 0 < δ ^ n := pow_pos hδ n
  have habs_inv : ENNReal.ofReal |(δ ^ n)⁻¹| = (ENNReal.ofReal (δ ^ n))⁻¹ := by
    rw [abs_of_pos (inv_pos.2 hδn_pos), ENNReal.ofReal_inv_of_pos hδn_pos]
  have hmap_vol : (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      (ENNReal.ofReal (δ ^ n) • volume).map φ := by
    rw [Measure.map_smul _ hφ_emb.measurable.aemeasurable, hmap_φ, habs_inv, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hδn_pos).ne' ENNReal.ofReal_ne_top, one_smul]
  have hint_eq : ∫⁻ x in ball x₀ δ, f x =
      ENNReal.ofReal (δ ^ n) *
        ∫⁻ ξ in ball (0 : EuclideanSpace ℝ (Fin n)) 1, f (φ ξ) := by
    rw [← hφ_img, setLIntegral_image_of_map_eq hφ_emb hmap_vol measurableSet_ball f,
      setLIntegral_smul_measure, smul_eq_mul]
  have hball : volume (ball x₀ δ) =
      ENNReal.ofReal (δ ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    simpa [finrank_euclidean_fin n] using
      (Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀ hδ)
  rw [hint_eq, hball, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hδn_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_assoc,
    mul_left_comm (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hδn_pos).ne' ENNReal.ofReal_ne_top, one_mul]

private lemma ziemer_unit_ball_kernel_bound {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β)
    (hβn : β < (n : ℝ)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {η : EuclideanSpace ℝ (Fin n)}, η ≠ 0 →
        ∫⁻ ξ in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            ENNReal.ofReal (‖ξ - η‖ ^ (β - (n : ℝ))) ≤
          ENNReal.ofReal C₀ * ENNReal.ofReal (‖η‖ ^ (β - (n : ℝ))) := by
  have hne : NeZero n := ⟨by omega⟩
  have hfin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < β - (n : ℝ) := by
    rw [finrank_euclidean_fin]
    linarith
  have hint3 : IntegrableOn (fun ζ : EuclideanSpace ℝ (Fin n) ↦ ‖ζ‖ ^ (β - (n : ℝ)))
      (ball 0 3) volume :=
    TauCeti.integrableOn_norm_rpow_ball hfin
  let I₃ : ℝ≥0∞ :=
    ∫⁻ ζ in ball (0 : EuclideanSpace ℝ (Fin n)) 3, ENNReal.ofReal (‖ζ‖ ^ (β - (n : ℝ)))
  have hI₃_lt : I₃ < ⊤ := by
    have heq : I₃ = ∫⁻ ζ in ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖‖ζ‖ ^ (β - (n : ℝ))‖ₑ :=
      setLIntegral_congr_fun measurableSet_ball fun ζ _ ↦ by
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg ζ) _)]
    rw [heq]
    exact hint3.hasFiniteIntegral
  let V₁ : ℝ≥0∞ := (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1)
  have hV₁_lt : V₁ < ⊤ := (unit_ball_volume_pos_and_lt_top n).2
  have hV₁_eq : V₁ = ENNReal.ofReal V₁.toReal := (ENNReal.ofReal_toReal hV₁_lt.ne).symm
  have hV₁_tr : 0 < V₁.toReal :=
    ENNReal.toReal_pos (unit_ball_volume_pos_and_lt_top n).1.ne' hV₁_lt.ne
  let C₀ : ℝ := max (2 ^ ((n : ℝ) - β) * I₃.toReal) (2 ^ ((n : ℝ) - β) * V₁.toReal)
  have h2pow : 0 < (2 : ℝ) ^ ((n : ℝ) - β) := Real.rpow_pos_of_pos two_pos _
  refine ⟨C₀, lt_of_lt_of_le (mul_pos h2pow hV₁_tr) (le_max_right _ _), ?_⟩
  intro η hη
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.2 hη
  have hexp_neg : β - (n : ℝ) < 0 := sub_neg.2 hβn
  by_cases hη_le : ‖η‖ ≤ 2
  · have hsub_ball : ∫⁻ ξ in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ENNReal.ofReal (‖ξ - η‖ ^ (β - (n : ℝ))) ≤ I₃ := by
      have hpres := measurePreserving_sub_right
        (volume : Measure (EuclideanSpace ℝ (Fin n))) η
      have hemb := (Homeomorph.subRight η).measurableEmbedding
      have htrans : ∫⁻ ξ in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            ENNReal.ofReal (‖ξ - η‖ ^ (β - (n : ℝ))) =
          ∫⁻ ζ in (Homeomorph.subRight η) '' ball 0 1,
            ENNReal.ofReal (‖ζ‖ ^ (β - (n : ℝ))) :=
        (setLIntegral_image_of_map_eq hemb hpres.map_eq.symm measurableSet_ball
          (fun ζ : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (‖ζ‖ ^ (β - (n : ℝ))))).symm
      rw [htrans]
      refine lintegral_mono_set ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [mem_ball, dist_zero_right] at hξ ⊢
      change ‖ξ - η‖ < 3
      calc ‖ξ - η‖ ≤ ‖ξ‖ + ‖η‖ := norm_sub_le ξ η
        _ < 1 + 2 := add_lt_add_of_lt_of_le hξ hη_le
        _ = 3 := by norm_num
    have hpow_le : 1 ≤ 2 ^ ((n : ℝ) - β) * ‖η‖ ^ (β - (n : ℝ)) := by
      have h1 : (2 : ℝ) ^ (β - (n : ℝ)) ≤ ‖η‖ ^ (β - (n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hη_pos hη_le hexp_neg.le
      have h2 : (2 : ℝ) ^ ((n : ℝ) - β) * (2 : ℝ) ^ (β - (n : ℝ)) = 1 := by
        rw [← Real.rpow_add two_pos, sub_add_sub_cancel', sub_self, Real.rpow_zero]
      nlinarith
    have hC_ge : 2 ^ ((n : ℝ) - β) * I₃.toReal ≤ C₀ := le_max_left _ _
    calc ∫⁻ ξ in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ENNReal.ofReal (‖ξ - η‖ ^ (β - (n : ℝ)))
        ≤ I₃ := hsub_ball
      _ = ENNReal.ofReal I₃.toReal := (ENNReal.ofReal_toReal hI₃_lt.ne).symm
      _ ≤ ENNReal.ofReal (I₃.toReal * (2 ^ ((n : ℝ) - β) * ‖η‖ ^ (β - (n : ℝ)))) :=
          ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right ENNReal.toReal_nonneg hpow_le)
      _ ≤ ENNReal.ofReal (C₀ * ‖η‖ ^ (β - (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal (by
            have : I₃.toReal * (2 ^ ((n : ℝ) - β) * ‖η‖ ^ (β - (n : ℝ))) =
                (2 ^ ((n : ℝ) - β) * I₃.toReal) * ‖η‖ ^ (β - (n : ℝ)) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hη_pos.le _))
      _ = ENNReal.ofReal C₀ * ENNReal.ofReal (‖η‖ ^ (β - (n : ℝ))) :=
          ENNReal.ofReal_mul (le_trans (by positivity) hC_ge)
  · push Not at hη_le
    have hpt : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ENNReal.ofReal (‖ξ - η‖ ^ (β - (n : ℝ))) ≤
          ENNReal.ofReal (2 ^ ((n : ℝ) - β) * ‖η‖ ^ (β - (n : ℝ))) := by
      intro ξ hξ
      rw [mem_ball, dist_zero_right] at hξ
      have hlow : ‖η‖ / 2 ≤ ‖ξ - η‖ := by
        have htri : ‖η‖ ≤ ‖η - ξ‖ + ‖ξ‖ := by
          simpa [sub_add_cancel] using norm_add_le (η - ξ) ξ
        rw [norm_sub_rev] at htri
        linarith
      have hpow : ‖ξ - η‖ ^ (β - (n : ℝ)) ≤ (‖η‖ / 2) ^ (β - (n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hη_pos) hlow hexp_neg.le
      have hsplit : (‖η‖ / 2) ^ (β - (n : ℝ)) =
          2 ^ ((n : ℝ) - β) * ‖η‖ ^ (β - (n : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hη_pos.le (inv_nonneg.2 two_pos.le),
          Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_sub, mul_comm]
      exact ENNReal.ofReal_le_ofReal (hpow.trans_eq hsplit)
    have hC_ge : 2 ^ ((n : ℝ) - β) * V₁.toReal ≤ C₀ := le_max_right _ _
    calc ∫⁻ ξ in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ENNReal.ofReal (‖ξ - η‖ ^ (β - (n : ℝ)))
        ≤ ∫⁻ _ in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            ENNReal.ofReal (2 ^ ((n : ℝ) - β) * ‖η‖ ^ (β - (n : ℝ))) :=
          setLIntegral_mono' measurableSet_ball hpt
      _ = ENNReal.ofReal (2 ^ ((n : ℝ) - β) * ‖η‖ ^ (β - (n : ℝ))) * V₁ := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal ((2 ^ ((n : ℝ) - β) * V₁.toReal) * ‖η‖ ^ (β - (n : ℝ))) := by
          nth_rw 1 [hV₁_eq]
          rw [← ENNReal.ofReal_mul (mul_nonneg h2pow.le (Real.rpow_nonneg hη_pos.le _))]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (C₀ * ‖η‖ ^ (β - (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hη_pos.le _))
      _ = ENNReal.ofReal C₀ * ENNReal.ofReal (‖η‖ ^ (β - (n : ℝ))) :=
          ENNReal.ofReal_mul (le_trans (by positivity) hC_ge)

/-- Ball-average bound for the Riesz-type kernel `‖x - y‖ ^ (β - n)` on `ℝⁿ` (`1 ≤ n`,
`0 < β < n`): there exists `C > 0` depending only on `(n, β)` such that for all `x₀ ≠ y`
and all `δ > 0`, the average of `‖x - y‖ ^ (β - n)` over `ball x₀ δ` is at most
`C * ‖x₀ - y‖ ^ (β - n)`. -/
theorem ziemer_ball_average_rpow_bound {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β)
    (hβn : β < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ y : EuclideanSpace ℝ (Fin n)}, x₀ ≠ y → ∀ {δ : ℝ}, 0 < δ →
        (volume (ball x₀ δ))⁻¹ *
            ∫⁻ x in ball x₀ δ, ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ))) ≤
          ENNReal.ofReal C * ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ))) := by
  obtain ⟨C₀, hC₀_pos, hunit⟩ := ziemer_unit_ball_kernel_bound hn hβ0 hβn
  let V₁ : ℝ≥0∞ := (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1)
  have hV₁_pos : 0 < V₁ := (unit_ball_volume_pos_and_lt_top n).1
  have hV₁_lt : V₁ < ⊤ := (unit_ball_volume_pos_and_lt_top n).2
  have hV₁_eq : V₁ = ENNReal.ofReal V₁.toReal := (ENNReal.ofReal_toReal hV₁_lt.ne).symm
  refine ⟨V₁.toReal⁻¹ * C₀, mul_pos (inv_pos.2 (ENNReal.toReal_pos hV₁_pos.ne' hV₁_lt.ne))
    hC₀_pos, ?_⟩
  intro x₀ y hx₀y δ hδ
  rw [lintegral_ball_affine_scale x₀ hδ]
  let η : EuclideanSpace ℝ (Fin n) := δ⁻¹ • (y - x₀)
  have hη_ne : η ≠ 0 := smul_ne_zero (inv_ne_zero hδ.ne') (sub_ne_zero.2 hx₀y.symm)
  have hscale_ker : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (‖(x₀ + δ • ξ) - y‖ ^ (β - (n : ℝ))) =
        ENNReal.ofReal (δ ^ (β - (n : ℝ))) * ENNReal.ofReal (‖ξ - η‖ ^ (β - (n : ℝ))) := by
    intro ξ
    have hvec : (x₀ + δ • ξ) - y = δ • (ξ - η) := by
      simp only [η, smul_sub, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
      abel
    rw [hvec, norm_smul, Real.norm_of_nonneg hδ.le,
      Real.mul_rpow hδ.le (norm_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]
  have hscale_rhs : ‖x₀ - y‖ ^ (β - (n : ℝ)) = δ ^ (β - (n : ℝ)) * ‖η‖ ^ (β - (n : ℝ)) := by
    have hvec : x₀ - y = δ • (-η) := by
      simp only [η, smul_neg, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, neg_sub]
    rw [hvec, norm_smul, norm_neg, Real.norm_of_nonneg hδ.le,
      Real.mul_rpow hδ.le (norm_nonneg _)]
  simp_rw [hscale_ker]
  rw [lintegral_const_mul' (ENNReal.ofReal (δ ^ (β - (n : ℝ)))) _ ENNReal.ofReal_ne_top,
    ← mul_assoc, mul_comm V₁⁻¹, mul_assoc]
  have hV₁_inv : V₁⁻¹ = ENNReal.ofReal V₁.toReal⁻¹ := by
    nth_rw 1 [hV₁_eq]
    exact (ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hV₁_pos.ne' hV₁_lt.ne)).symm
  calc ENNReal.ofReal (δ ^ (β - (n : ℝ))) *
        (V₁⁻¹ * ∫⁻ ξ in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ENNReal.ofReal (‖ξ - η‖ ^ (β - (n : ℝ))))
      ≤ ENNReal.ofReal (δ ^ (β - (n : ℝ))) *
          (V₁⁻¹ * (ENNReal.ofReal C₀ * ENNReal.ofReal (‖η‖ ^ (β - (n : ℝ))))) := by
        gcongr
        exact hunit hη_ne
    _ = ENNReal.ofReal (V₁.toReal⁻¹ * C₀) *
          ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ))) := by
        rw [hV₁_inv, hscale_rhs, ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _),
          ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg)]
        ring

end ZiemerKernel

/-! ### Part 2: Nonexistence for `β ≤ 0` and `0 < β < n` (Theorem 1.3) -/

section Nonexistence

private lemma not_lintegral_ball_norm_sub_rpow_eq_top_of_le_zero {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ : β ≤ 0) (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in ball x₀ R, ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ))) = ⊤ := by
  have hne : NeZero n := ⟨by omega⟩
  have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀
  have hemb := (Homeomorph.addRight x₀).measurableEmbedding
  have himg : (Homeomorph.addRight x₀) '' ball 0 R = ball x₀ R := by
    ext y
    simp only [mem_image, mem_ball, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨y - x₀, hy, sub_add_cancel y x₀⟩
  have htrans : ∫⁻ y in ball x₀ R, ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ))) =
      ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal (‖z‖ ^ (β - (n : ℝ))) := by
    rw [← himg, setLIntegral_image_of_map_eq hemb hpres.map_eq.symm measurableSet_ball]
    refine setLIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    simp [norm_neg]
  rw [htrans]
  by_contra hlt
  have hlt' : ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) R,
      ENNReal.ofReal (‖z‖ ^ (β - (n : ℝ))) < ⊤ :=
    lt_top_iff_ne_top.2 hlt
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (β - (n : ℝ)))
      (ball 0 R) volume := by
    refine ⟨((continuous_norm.measurable).pow_const _).aestronglyMeasurable, ?_⟩
    change ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖‖z‖ ^ (β - (n : ℝ))‖ₑ < ⊤
    have heq : ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖‖z‖ ^ (β - (n : ℝ))‖ₑ =
        ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal (‖z‖ ^ (β - (n : ℝ))) :=
      setLIntegral_congr_fun measurableSet_ball fun z _ ↦
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg z) _)
    rw [heq]
    exact hlt'
  have hfin := (TauCeti.integrableOn_norm_rpow_ball_iff (mu := volume) hR).1 hint
  rw [finrank_euclidean_fin] at hfin
  linarith

private lemma ann_point_bounds {n : ℕ} (hn : 1 ≤ n) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n), x₀ ≠ 0 ∧ ‖x₀‖ = 3 / 4 ∧
      ∀ y ∈ closedBall x₀ (3 / 8), y ≠ 0 ∧ 3 / 8 ≤ ‖y‖ ∧ ‖y‖ ≤ 9 / 8 := by
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (3 / 4 : ℝ)
  have hnorm : ‖x₀‖ = 3 / 4 := by
    rw [norm_euclidean_single, abs_of_pos (by norm_num)]
  have hx₀ : x₀ ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  refine ⟨x₀, hx₀, hnorm, fun y hy ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hy
  have hlo : 3 / 8 ≤ ‖y‖ := by
    have htri : ‖x₀‖ ≤ ‖x₀ - y‖ + ‖y‖ := by
      simpa [sub_add_cancel] using norm_add_le (x₀ - y) y
    rw [norm_sub_rev] at htri
    linarith
  have hhi : ‖y‖ ≤ 9 / 8 := by
    have htri : ‖y‖ ≤ ‖x₀‖ + ‖y - x₀‖ := by
      simpa [add_sub_cancel] using norm_add_le x₀ (y - x₀)
    linarith
  exact ⟨norm_ne_zero_iff.1 (by linarith), hlo, hhi⟩

private lemma no_pos_sol_of_beta_le_zero_of_pos_p₂ {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ : β ≤ 0) (hp₂ : 0 < p₂) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsReversedHerbstELSolutionOn n β p₁ p₂ u v) : False := by
  rw [isReversedHerbstELSolutionOn_def] at hsol
  rcases hsol with ⟨_, hv_pos, _, hv_loc, heq1, _⟩
  obtain ⟨x₀, hx₀, _, hball_bds⟩ := ann_point_bounds hn
  have hK_sub : closedBall x₀ (3 / 8) ⊆ {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    fun y hy ↦ (hball_bds y hy).1
  obtain ⟨M, _, hM⟩ := hv_loc.exists_ae_bound (isCompact_closedBall x₀ (3 / 8)) hK_sub
  let M₁ : ℝ := max M 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let c₀ : ℝ := M₁ ^ (-p₂) * (9 / 8 : ℝ) ^ β
  have hc₀_pos : 0 < c₀ :=
    mul_pos (Real.rpow_pos_of_pos hM₁_pos _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hle_ae : ∀ᵐ y ∂(volume.restrict (ball x₀ (3 / 8))),
      ENNReal.ofReal c₀ * ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ))) ≤
        ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ)) * v y ^ (-p₂) * ‖y‖ ^ β) := by
    have hM_ball : ∀ᵐ y ∂(volume.restrict (ball x₀ (3 / 8))), ‖v y‖ ≤ M :=
      ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hM
    filter_upwards [ae_restrict_mem measurableSet_ball, hM_ball] with y hy hvy
    obtain ⟨hy0, _, hy_hi⟩ := hball_bds y (ball_subset_closedBall hy)
    have hvy_pos : 0 < v y := hv_pos y hy0
    have hvy_le : v y ≤ M₁ := (le_abs_self (v y)).trans (hvy.trans (le_max_left M 1))
    have hvp : M₁ ^ (-p₂) ≤ v y ^ (-p₂) :=
      Real.rpow_le_rpow_of_nonpos hvy_pos hvy_le (neg_nonpos.2 hp₂.le)
    have hyb : (9 / 8 : ℝ) ^ β ≤ ‖y‖ ^ β :=
      Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hy0) hy_hi hβ
    rw [← ENNReal.ofReal_mul hc₀_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc c₀ * ‖x₀ - y‖ ^ (β - (n : ℝ))
        = ‖x₀ - y‖ ^ (β - (n : ℝ)) * (M₁ ^ (-p₂) * (9 / 8 : ℝ) ^ β) := by ring
      _ ≤ ‖x₀ - y‖ ^ (β - (n : ℝ)) * (v y ^ (-p₂) * ‖y‖ ^ β) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hvp hyb (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_nonneg hvy_pos.le _))
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖x₀ - y‖ ^ (β - (n : ℝ)) * v y ^ (-p₂) * ‖y‖ ^ β := by ring
  have htop_le : ⊤ ≤ ENNReal.ofReal (u x₀) := by
    calc (⊤ : ℝ≥0∞)
        = ENNReal.ofReal c₀ *
            ∫⁻ y in ball x₀ (3 / 8), ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ))) := by
          rw [not_lintegral_ball_norm_sub_rpow_eq_top_of_le_zero hn hβ x₀ (by norm_num),
            ENNReal.mul_top (ENNReal.ofReal_pos.2 hc₀_pos).ne']
      _ ≤ ∫⁻ y in ball x₀ (3 / 8),
            ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ)) * v y ^ (-p₂) * ‖y‖ ^ β) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono_ae hle_ae
      _ ≤ ∫⁻ y : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ)) * v y ^ (-p₂) * ‖y‖ ^ β) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (u x₀) := (heq1 x₀ hx₀).symm
  exact not_lt_of_ge htop_le ENNReal.ofReal_lt_top

private lemma no_pos_sol_of_beta_le_zero_of_pos_p₁ {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ : β ≤ 0) (hp₁ : 0 < p₁) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsReversedHerbstELSolutionOn n β p₁ p₂ u v) : False := by
  rw [isReversedHerbstELSolutionOn_def] at hsol
  rcases hsol with ⟨hu_pos, _, hu_loc, _, _, heq2⟩
  obtain ⟨x₀, hx₀, _, hball_bds⟩ := ann_point_bounds hn
  have hK_sub : closedBall x₀ (3 / 8) ⊆ {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    fun y hy ↦ (hball_bds y hy).1
  obtain ⟨M, _, hM⟩ := hu_loc.exists_ae_bound (isCompact_closedBall x₀ (3 / 8)) hK_sub
  let M₁ : ℝ := max M 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let c₀ : ℝ := M₁ ^ (-p₁) * ‖x₀‖ ^ β
  have hc₀_pos : 0 < c₀ :=
    mul_pos (Real.rpow_pos_of_pos hM₁_pos _)
      (Real.rpow_pos_of_pos (norm_pos_iff.2 hx₀) _)
  have hle_ae : ∀ᵐ y ∂(volume.restrict (ball x₀ (3 / 8))),
      ENNReal.ofReal c₀ * ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ))) ≤
        ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) * ‖x₀‖ ^ β) := by
    have hM_ball : ∀ᵐ y ∂(volume.restrict (ball x₀ (3 / 8))), ‖u y‖ ≤ M :=
      ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hM
    filter_upwards [ae_restrict_mem measurableSet_ball, hM_ball] with y hy huy
    obtain ⟨hy0, _, _⟩ := hball_bds y (ball_subset_closedBall hy)
    have huy_pos : 0 < u y := hu_pos y hy0
    have huy_le : u y ≤ M₁ := (le_abs_self (u y)).trans (huy.trans (le_max_left M 1))
    have hup : M₁ ^ (-p₁) ≤ u y ^ (-p₁) :=
      Real.rpow_le_rpow_of_nonpos huy_pos huy_le (neg_nonpos.2 hp₁.le)
    rw [← ENNReal.ofReal_mul hc₀_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc c₀ * ‖x₀ - y‖ ^ (β - (n : ℝ))
        = ‖x₀ - y‖ ^ (β - (n : ℝ)) * M₁ ^ (-p₁) * ‖x₀‖ ^ β := by ring
      _ ≤ ‖x₀ - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) * ‖x₀‖ ^ β :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖x₀ - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) * ‖x₀‖ ^ β := rfl
  have htop_le : ⊤ ≤ ENNReal.ofReal (v x₀) := by
    calc (⊤ : ℝ≥0∞)
        = ENNReal.ofReal c₀ *
            ∫⁻ y in ball x₀ (3 / 8), ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ))) := by
          rw [not_lintegral_ball_norm_sub_rpow_eq_top_of_le_zero hn hβ x₀ (by norm_num),
            ENNReal.mul_top (ENNReal.ofReal_pos.2 hc₀_pos).ne']
      _ ≤ ∫⁻ y in ball x₀ (3 / 8),
            ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) * ‖x₀‖ ^ β) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono_ae hle_ae
      _ ≤ ∫⁻ y : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) * ‖x₀‖ ^ β) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (v x₀) := (heq2 x₀ hx₀).symm
  exact not_lt_of_ge htop_le ENNReal.ofReal_lt_top

private lemma no_pos_sol_of_beta_le_zero {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ : β ≤ 0) (hmax : 0 < max p₁ p₂) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsReversedHerbstELSolutionOn n β p₁ p₂ u v) : False := by
  rcases lt_max_iff.1 hmax with hp₁ | hp₂
  · exact no_pos_sol_of_beta_le_zero_of_pos_p₁ hn hβ hp₁ hsol
  · exact no_pos_sol_of_beta_le_zero_of_pos_p₂ hn hβ hp₂ hsol

private lemma tonelli_kernel_ball_average_le {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β)
    (hβn : β < (n : ℝ)) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEMeasurable g volume)
    (hf_eq : ∀ x, x ≠ 0 → ENNReal.ofReal (f x) =
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ)) * g y)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin n)}, x₀ ≠ 0 → ∀ {δ : ℝ}, 0 < δ →
        (volume (ball x₀ δ))⁻¹ * ∫⁻ x in ball x₀ δ, ENNReal.ofReal (f x) ≤
          ENNReal.ofReal C * ENNReal.ofReal (f x₀) := by
  obtain ⟨C, hC_pos, hziem⟩ := ziemer_ball_average_rpow_bound hn hβ0 hβn
  refine ⟨C, hC_pos, fun {x₀} hx₀ {δ} hδ ↦ ?_⟩
  have hne : NeZero n := ⟨by omega⟩
  let B := ball x₀ δ
  have hmB0 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) B :=
    isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hδ⟩
  have hae_x : ∀ᵐ x ∂(volume.restrict B),
      ENNReal.ofReal (f x) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ))) * ENNReal.ofReal (g y) := by
    have h0 : ∀ᵐ x ∂(volume.restrict B), x ≠ 0 :=
      ae_restrict_of_ae ((volume : Measure (EuclideanSpace ℝ (Fin n))).ae_ne 0)
    filter_upwards [h0] with x hx
    rw [hf_eq x hx]
    refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin n))).ae_ne 0] with y _
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  have hprod_meas : AEMeasurable
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ))) * ENNReal.ofReal (g y))
      ((volume.restrict B).prod volume) := by
    have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖p.1 - p.2‖ ^ (β - (n : ℝ))) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _)
    exact hm1.aemeasurable.mul
      ((ENNReal.measurable_ofReal.comp_aemeasurable hg_meas).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  have hswap : ∫⁻ x in B, ENNReal.ofReal (f x) =
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        (∫⁻ x in B, ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ)))) * ENNReal.ofReal (g y) := by
    rw [lintegral_congr_ae hae_x, lintegral_lintegral_swap hprod_meas]
    refine lintegral_congr fun y ↦ ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  rw [hswap, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hmB0.ne')]
  have hae_y : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      (volume B)⁻¹ *
          ((∫⁻ x in B, ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ)))) * ENNReal.ofReal (g y)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ)) * g y) := by
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin n))).ae_ne x₀] with y hyx₀
    rw [← mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hziem hyx₀.symm hδ) zero_le
  calc ∫⁻ y, (volume B)⁻¹ *
          ((∫⁻ x in B, ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ)))) * ENNReal.ofReal (g y))
      ≤ ∫⁻ y, ENNReal.ofReal C * ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ)) * g y) :=
        lintegral_mono_ae hae_y
    _ = ENNReal.ofReal C *
          ∫⁻ y, ENNReal.ofReal (‖x₀ - y‖ ^ (β - (n : ℝ)) * g y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal C * ENNReal.ofReal (f x₀) := by rw [hf_eq x₀ hx₀]

private lemma holder_rpow_neg_set_bound {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_pos : 0 < volume S) (hS_top : volume S < ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEMeasurable f volume)
    (hf_pos : ∀ x, x ≠ 0 → 0 < f x) {p B : ℝ} (hp : 0 < p) (hB : 0 < B)
    (havg : ∫⁻ x in S, ENNReal.ofReal (f x) ≤ volume S * ENNReal.ofReal B) :
    volume S * ENNReal.ofReal (B ^ (-p)) ≤ ∫⁻ x in S, ENNReal.ofReal (f x ^ (-p)) := by
  have hne : NeZero n := ⟨by omega⟩
  let mS : ℝ≥0∞ := volume S
  let μS : Measure (EuclideanSpace ℝ (Fin n)) := mS⁻¹ • volume.restrict S
  have hμS_univ : μS Set.univ = 1 := by
    simp [μS, mS, ENNReal.inv_mul_cancel hS_pos.ne' hS_top.ne]
  let r : ℝ := (p + 1) / p
  let s : ℝ := p + 1
  have hrs : r.HolderConjugate s := by
    refine Real.holderConjugate_iff.2 ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hp]
      linarith
    · simp only [r, s]
      field_simp [hp.ne']
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x) ^ (p / (p + 1))
  let G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x) ^ (-p / (p + 1))
  have hF_meas : AEMeasurable F μS :=
    ((ENNReal.measurable_ofReal.comp_aemeasurable hf_meas).mono_measure
      Measure.restrict_le_self).smul_measure _ |>.pow_const _
  have hG_meas : AEMeasurable G μS :=
    ((ENNReal.measurable_ofReal.comp_aemeasurable hf_meas).mono_measure
      Measure.restrict_le_self).smul_measure _ |>.pow_const _
  have hFG_ae : (fun x ↦ F x * G x) =ᵐ[μS] fun _ ↦ 1 := by
    have h0 : ∀ᵐ x ∂μS, x ≠ 0 := by
      rw [ae_iff]
      simp [μS, measure_singleton]
    filter_upwards [h0] with x hx
    have hfx : 0 < ENNReal.ofReal (f x) := ENNReal.ofReal_pos.2 (hf_pos x hx)
    simp only [F, G]
    rw [← ENNReal.rpow_add _ _ hfx.ne' ENNReal.ofReal_ne_top]
    have hexp : p / (p + 1) + -p / (p + 1) = 0 := by ring
    rw [hexp, ENNReal.rpow_zero]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μS hrs hF_meas hG_meas
  simp only [Pi.mul_apply] at hholder
  have h1 : ∫⁻ x, F x * G x ∂μS = 1 := by
    rw [lintegral_congr_ae hFG_ae, lintegral_const, hμS_univ, one_mul]
  have hF_pow : ∫⁻ x, F x ^ r ∂μS = mS⁻¹ * ∫⁻ x in S, ENNReal.ofReal (f x) := by
    have heq : (fun x ↦ F x ^ r) = fun x ↦ ENNReal.ofReal (f x) := by
      funext x
      simp only [F, r]
      rw [← ENNReal.rpow_mul, show p / (p + 1) * ((p + 1) / p) = 1 by
        field_simp [hp.ne', (by linarith : p + 1 ≠ 0)], ENNReal.rpow_one]
    rw [heq]
    simp [μS, lintegral_smul_measure, smul_eq_mul]
  have hG_pow : ∫⁻ x, G x ^ s ∂μS = mS⁻¹ * ∫⁻ x in S, ENNReal.ofReal (f x ^ (-p)) := by
    have heq : (fun x ↦ G x ^ s) =ᵐ[μS] fun x ↦ ENNReal.ofReal (f x ^ (-p)) := by
      have h0 : ∀ᵐ x ∂μS, x ≠ 0 := by
        rw [ae_iff]
        simp [μS, measure_singleton]
      filter_upwards [h0] with x hx
      simp only [G, s]
      rw [← ENNReal.rpow_mul, show -p / (p + 1) * (p + 1) = -p by
        field_simp [(by linarith : p + 1 ≠ 0)], ENNReal.ofReal_rpow_of_pos (hf_pos x hx)]
    rw [lintegral_congr_ae heq]
    simp [μS, lintegral_smul_measure, smul_eq_mul]
  rw [h1, hF_pow, hG_pow] at hholder
  have hF_ub : mS⁻¹ * ∫⁻ x in S, ENNReal.ofReal (f x) ≤ ENNReal.ofReal B := by
    calc mS⁻¹ * ∫⁻ x in S, ENNReal.ofReal (f x)
        ≤ mS⁻¹ * (mS * ENNReal.ofReal B) := by gcongr
      _ = ENNReal.ofReal B := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hS_pos.ne' hS_top.ne, one_mul]
  have hprod_le : 1 ≤ ENNReal.ofReal B ^ (p / (p + 1)) *
      (mS⁻¹ * ∫⁻ x in S, ENNReal.ofReal (f x ^ (-p))) ^ (1 / (p + 1)) := by
    have hr1 : 1 / r = p / (p + 1) := by simp [r]
    have hs1 : 1 / s = 1 / (p + 1) := rfl
    rw [hr1, hs1] at hholder
    exact hholder.trans (mul_le_mul_of_nonneg_right
      (ENNReal.rpow_le_rpow hF_ub (by positivity)) zero_le)
  have hpow_s := ENNReal.rpow_le_rpow hprod_le (by positivity : 0 ≤ p + 1)
  rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show p / (p + 1) * (p + 1) = p by field_simp [(by linarith : p + 1 ≠ 0)],
    show 1 / (p + 1) * (p + 1) = 1 by field_simp [(by linarith : p + 1 ≠ 0)],
    ENNReal.rpow_one] at hpow_s
  have hBp_pos : 0 < ENNReal.ofReal B ^ p :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hB) ENNReal.ofReal_ne_top
  have hBp_top : ENNReal.ofReal B ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hinv_le : ENNReal.ofReal (B ^ (-p)) ≤ mS⁻¹ * ∫⁻ x in S, ENNReal.ofReal (f x ^ (-p)) := by
    rw [Real.rpow_neg hB.le p, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hB p),
      ← ENNReal.ofReal_rpow_of_pos hB]
    calc (ENNReal.ofReal B ^ p)⁻¹
        = (ENNReal.ofReal B ^ p)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (ENNReal.ofReal B ^ p)⁻¹ *
            (ENNReal.ofReal B ^ p * (mS⁻¹ * ∫⁻ x in S, ENNReal.ofReal (f x ^ (-p)))) := by
          gcongr
      _ = mS⁻¹ * ∫⁻ x in S, ENNReal.ofReal (f x ^ (-p)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hBp_pos.ne' hBp_top, one_mul]
  calc mS * ENNReal.ofReal (B ^ (-p))
      ≤ mS * (mS⁻¹ * ∫⁻ x in S, ENNReal.ofReal (f x ^ (-p))) := by gcongr
    _ = ∫⁻ x in S, ENNReal.ofReal (f x ^ (-p)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hS_pos.ne' hS_top.ne, one_mul]

private lemma rpow_div_gt_of_le {M K γ : ℝ} (hM : 0 ≤ M) (hK : 0 < K) (hγ : 0 < γ)
    {δ : ℝ} (hδ : (M / K) ^ (1 / γ) ≤ δ) : M ≤ K * δ ^ γ := by
  have hpow : M / K ≤ δ ^ γ := by
    calc M / K
        = ((M / K) ^ (1 / γ)) ^ γ := by
          rw [← Real.rpow_mul (div_nonneg hM hK.le), one_div_mul_cancel hγ.ne', Real.rpow_one]
      _ ≤ δ ^ γ := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hM hK.le) _) hδ hγ.le
  calc M = K * (M / K) := by field_simp [hK.ne']
    _ ≤ K * δ ^ γ := mul_le_mul_of_nonneg_left hpow hK.le

private lemma no_pos_sol_of_zero_lt_beta_lt_n_of_pos_p₁ {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ0 : 0 < β) (hβn : β < (n : ℝ)) (hp₁ : 0 < p₁)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsReversedHerbstELSolutionOn n β p₁ p₂ u v) : False := by
  rw [isReversedHerbstELSolutionOn_def] at hsol
  rcases hsol with ⟨hu_pos, hv_pos, hu_loc, hv_loc, heq1, heq2⟩
  have hne : NeZero n := ⟨by omega⟩
  have hu_meas : AEMeasurable u volume :=
    (hu_loc.aestronglyMeasurable_compl_zero hn).aemeasurable
  have hv_meas : AEMeasurable v volume :=
    (hv_loc.aestronglyMeasurable_compl_zero hn).aemeasurable
  have hg_meas : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ v y ^ (-p₂) * ‖y‖ ^ β) volume :=
    (hv_meas.pow_const _).mul ((continuous_norm.measurable).pow_const _).aemeasurable
  obtain ⟨C, hC_pos, havg_u⟩ := tonelli_kernel_ball_average_le hn hβ0 hβn hg_meas
    (fun x hx ↦ by simpa [mul_assoc] using heq1 x hx)
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hx₀ : x₀ ≠ 0 := by
    intro h
    have h0 : ‖x₀‖ = 0 := by simp [h]
    rw [norm_euclidean_single, abs_one] at h0
    norm_num at h0
  have hux₀ : 0 < u x₀ := hu_pos x₀ hx₀
  have hvx₀ : 0 < v x₀ := hv_pos x₀ hx₀
  let V₁ : ℝ≥0∞ := (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1)
  have hV₁_pos : 0 < V₁ := (unit_ball_volume_pos_and_lt_top n).1
  have hV₁_lt : V₁ < ⊤ := (unit_ball_volume_pos_and_lt_top n).2
  let K₀ : ℝ := (C * u x₀) ^ (-p₁) * ‖x₀‖ ^ β * V₁.toReal
  have hK₀_pos : 0 < K₀ :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos hC_pos hux₀) _)
      (Real.rpow_pos_of_pos (norm_pos_iff.2 hx₀) _))
      (ENNReal.toReal_pos hV₁_pos.ne' hV₁_lt.ne)
  have hbound : ∀ {δ : ℝ}, 0 < δ → K₀ * δ ^ β ≤ v x₀ := by
    intro δ hδ
    let B := ball x₀ δ
    have hmB_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) B :=
      isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hδ⟩
    have hmB_top : (volume : Measure (EuclideanSpace ℝ (Fin n))) B < ⊤ := measure_ball_lt_top
    have hu_ball : ∫⁻ x in B, ENNReal.ofReal (u x) ≤
        volume B * ENNReal.ofReal (C * u x₀) := by
      have h1 := mul_le_mul_of_nonneg_left (havg_u hx₀ hδ) (zero_le : 0 ≤ volume B)
      rwa [← mul_assoc, ENNReal.mul_inv_cancel hmB_pos.ne' hmB_top.ne, one_mul,
        ← ENNReal.ofReal_mul hC_pos.le] at h1
    have hup_ball : volume B * ENNReal.ofReal ((C * u x₀) ^ (-p₁)) ≤
        ∫⁻ x in B, ENNReal.ofReal (u x ^ (-p₁)) :=
      holder_rpow_neg_set_bound hn hmB_pos hmB_top hu_meas hu_pos hp₁
        (mul_pos hC_pos hux₀) hu_ball
    have hker_lb : ∀ᵐ x ∂(volume.restrict B),
        ENNReal.ofReal (δ ^ (β - (n : ℝ)) * ‖x₀‖ ^ β) * ENNReal.ofReal (u x ^ (-p₁)) ≤
          ENNReal.ofReal (‖x₀ - x‖ ^ (β - (n : ℝ)) * u x ^ (-p₁) * ‖x₀‖ ^ β) := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae ((volume : Measure (EuclideanSpace ℝ (Fin n))).ae_ne x₀),
        ae_restrict_of_ae ((volume : Measure (EuclideanSpace ℝ (Fin n))).ae_ne 0)] with
          x hx hxx₀ hx0
      rw [mem_ball, dist_comm, dist_eq_norm] at hx
      have hpow : δ ^ (β - (n : ℝ)) ≤ ‖x₀ - x‖ ^ (β - (n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 (sub_ne_zero.2 hxx₀.symm)) hx.le
          (sub_nonpos.2 hβn.le)
      rw [← ENNReal.ofReal_mul
        (mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg (norm_nonneg _) _))]
      refine ENNReal.ofReal_le_ofReal ?_
      calc δ ^ (β - (n : ℝ)) * ‖x₀‖ ^ β * u x ^ (-p₁)
          = (δ ^ (β - (n : ℝ)) * u x ^ (-p₁)) * ‖x₀‖ ^ β := by ring
        _ ≤ (‖x₀ - x‖ ^ (β - (n : ℝ)) * u x ^ (-p₁)) * ‖x₀‖ ^ β :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (hu_pos x hx0).le _))
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = ‖x₀ - x‖ ^ (β - (n : ℝ)) * u x ^ (-p₁) * ‖x₀‖ ^ β := by ring
    have hmB_eq : volume B = ENNReal.ofReal (δ ^ n) * V₁ := by
      simpa [B, finrank_euclidean_fin n] using
        (Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀ hδ)
    have henn : ENNReal.ofReal (K₀ * δ ^ β) ≤ ENNReal.ofReal (v x₀) := by
      calc ENNReal.ofReal (K₀ * δ ^ β)
          = ENNReal.ofReal (δ ^ (β - (n : ℝ)) * ‖x₀‖ ^ β) *
              (volume B * ENNReal.ofReal ((C * u x₀) ^ (-p₁))) := by
            rw [hmB_eq, ← ENNReal.ofReal_toReal hV₁_lt.ne,
              ← ENNReal.ofReal_mul (pow_nonneg hδ.le n),
              ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hδ.le n) ENNReal.toReal_nonneg),
              ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hδ.le _)
                (Real.rpow_nonneg (norm_nonneg _) _))]
            congr 1
            have hδ_exp : δ ^ (β - (n : ℝ)) * (δ ^ n : ℝ) = δ ^ β := by
              rw [← Real.rpow_natCast δ n, ← Real.rpow_add hδ, sub_add_cancel]
            calc K₀ * δ ^ β
                = (C * u x₀) ^ (-p₁) * ‖x₀‖ ^ β * V₁.toReal * (δ ^ (β - (n : ℝ)) * δ ^ n) := by
                  rw [hδ_exp]
              _ = δ ^ (β - (n : ℝ)) * ‖x₀‖ ^ β * (δ ^ n * V₁.toReal * (C * u x₀) ^ (-p₁)) := by
                  ring
        _ ≤ ENNReal.ofReal (δ ^ (β - (n : ℝ)) * ‖x₀‖ ^ β) *
              ∫⁻ x in B, ENNReal.ofReal (u x ^ (-p₁)) := by gcongr
        _ ≤ ∫⁻ x in B, ENNReal.ofReal (‖x₀ - x‖ ^ (β - (n : ℝ)) * u x ^ (-p₁) * ‖x₀‖ ^ β) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono_ae hker_lb
        _ ≤ ∫⁻ x : EuclideanSpace ℝ (Fin n),
              ENNReal.ofReal (‖x₀ - x‖ ^ (β - (n : ℝ)) * u x ^ (-p₁) * ‖x₀‖ ^ β) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (v x₀) := (heq2 x₀ hx₀).symm
    exact (ENNReal.ofReal_le_ofReal_iff hvx₀.le).1 henn
  let δ : ℝ := max 1 (((v x₀ + 1) / K₀) ^ (1 / β))
  have hcontra : v x₀ + 1 ≤ v x₀ :=
    (rpow_div_gt_of_le (by linarith) hK₀_pos hβ0 (le_max_right _ _)).trans
      (hbound (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  linarith

private lemma annulus_ball_sdiff_closedBall_volume {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ4 : 4 * ‖x₀‖ < δ) :
    let B := ball x₀ δ
    let A := B \ closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)
    ENNReal.ofReal (1 / 2 : ℝ) * volume B ≤ volume A ∧
      0 < volume A ∧ volume A < ⊤ := by
  have hne : NeZero n := ⟨by omega⟩
  have hδ_pos : 0 < δ := lt_of_le_of_lt (mul_nonneg (by norm_num) (norm_nonneg x₀)) hδ4
  let B := ball x₀ δ
  let C₀ := closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)
  let A := B \ C₀
  have hC₀_sub : C₀ ⊆ B := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_eq_norm]
    calc ‖z - x₀‖ ≤ ‖z‖ + ‖x₀‖ := norm_sub_le z x₀
      _ < δ / 2 + δ / 4 := by linarith
      _ < δ := by linarith
  have hmB_pos : 0 < volume B := isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hδ_pos⟩
  have hmB_top : volume B < ⊤ := measure_ball_lt_top
  let V₁ : ℝ≥0∞ := (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1)
  have hmB_eq : volume B = ENNReal.ofReal (δ ^ n) * V₁ := by
    simpa [B, finrank_euclidean_fin n] using
      (Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀ hδ_pos)
  have hmC₀_eq : volume C₀ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume B := by
    have hcb : volume C₀ = volume (ball (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)) :=
      Measure.addHaar_closedBall_eq_addHaar_ball volume 0 (δ / 2)
    have hb2 : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)) =
        ENNReal.ofReal ((δ / 2) ^ n) * V₁ := by
      simpa [finrank_euclidean_fin n] using
        (Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) 0
          (half_pos hδ_pos))
    rw [hcb, hb2, hmB_eq, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (by norm_num) n)]
    congr 2
    ring
  have hhalf_pow : (1 / 2 : ℝ) ^ n ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hmC₀_le : volume C₀ ≤ ENNReal.ofReal (1 / 2 : ℝ) * volume B := by
    rw [hmC₀_eq]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hhalf_pow) zero_le
  have hsum : ENNReal.ofReal (1 / 2 : ℝ) * volume B + ENNReal.ofReal (1 / 2 : ℝ) * volume B =
      volume B := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hmA_ge : ENNReal.ofReal (1 / 2 : ℝ) * volume B ≤ volume A := by
    rw [measure_sdiff hC₀_sub isClosed_closedBall.nullMeasurableSet
      ((measure_mono hC₀_sub).trans_lt hmB_top).ne]
    exact ENNReal.le_sub_of_add_le_right ((measure_mono hC₀_sub).trans_lt hmB_top).ne
      ((add_le_add_right hmC₀_le _).trans_eq hsum)
  exact ⟨hmA_ge,
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne' hmB_pos.ne') hmA_ge,
    (measure_mono sdiff_subset).trans_lt hmB_top⟩

private lemma no_pos_sol_of_zero_lt_beta_lt_n_of_pos_p₂_lt_two {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ0 : 0 < β) (hβn : β < (n : ℝ)) (hp₂0 : 0 < p₂) (hp₂2 : p₂ < 2)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsReversedHerbstELSolutionOn n β p₁ p₂ u v) : False := by
  rw [isReversedHerbstELSolutionOn_def] at hsol
  rcases hsol with ⟨hu_pos, hv_pos, hu_loc, hv_loc, heq1, heq2⟩
  have hne : NeZero n := ⟨by omega⟩
  have hu_meas : AEMeasurable u volume :=
    (hu_loc.aestronglyMeasurable_compl_zero hn).aemeasurable
  have hv_meas : AEMeasurable v volume :=
    (hv_loc.aestronglyMeasurable_compl_zero hn).aemeasurable
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ (-β) * v x
  have hw_meas : AEMeasurable w volume :=
    (((continuous_norm.measurable).pow_const _).aemeasurable).mul hv_meas
  have hw_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < w x :=
    fun x hx ↦ mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _) (hv_pos x hx)
  have hw_eq : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ENNReal.ofReal (w x) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁)) := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hnx.le _), heq2 x hx,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hnx.le _)]
    congr 1
    calc ‖x‖ ^ (-β) * (‖x - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) * ‖x‖ ^ β)
        = (‖x‖ ^ (-β) * ‖x‖ ^ β) * (‖x - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁)) := by ring
      _ = ‖x - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) := by
          rw [← Real.rpow_add hnx, neg_add_cancel, Real.rpow_zero, one_mul]
  obtain ⟨C, hC_pos, havg_w⟩ :=
    tonelli_kernel_ball_average_le hn hβ0 hβn (hu_meas.pow_const _) hw_eq
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hx₀ : x₀ ≠ 0 := by
    intro h
    have h0 : ‖x₀‖ = 0 := by simp [h]
    rw [norm_euclidean_single, abs_one] at h0
    norm_num at h0
  have hux₀ : 0 < u x₀ := hu_pos x₀ hx₀
  have hwx₀ : 0 < w x₀ := hw_pos x₀ hx₀
  let V₁ : ℝ≥0∞ := (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1)
  have hV₁_pos : 0 < V₁ := (unit_ball_volume_pos_and_lt_top n).1
  have hV₁_lt : V₁ < ⊤ := (unit_ball_volume_pos_and_lt_top n).2
  let c₁ : ℝ := min ((1 / 2 : ℝ) ^ (β * (1 - p₂))) ((5 / 4 : ℝ) ^ (β * (1 - p₂)))
  have hc₁_pos : 0 < c₁ := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  let γ : ℝ := β * (2 - p₂)
  have hγ_pos : 0 < γ := mul_pos hβ0 (sub_pos.2 hp₂2)
  let K₁ : ℝ := c₁ * (2 * C * w x₀) ^ (-p₂) * (1 / 2 : ℝ) * V₁.toReal
  have hK₁_pos : 0 < K₁ := by
    have h1 : 0 < (2 * C * w x₀) ^ (-p₂) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < V₁.toReal := ENNReal.toReal_pos hV₁_pos.ne' hV₁_lt.ne
    positivity
  have hbound : ∀ {δ : ℝ}, 4 * ‖x₀‖ < δ → K₁ * δ ^ γ ≤ u x₀ := by
    intro δ hδ4
    have hδ_pos : 0 < δ := lt_of_le_of_lt (mul_nonneg (by norm_num) (norm_nonneg x₀)) hδ4
    let B := ball x₀ δ
    let A := B \ closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)
    obtain ⟨hmA_ge, hmA_pos, hmA_top⟩ := annulus_ball_sdiff_closedBall_volume hn hδ4
    have hmB_pos : 0 < volume B := isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hδ_pos⟩
    have hmB_top : volume B < ⊤ := measure_ball_lt_top
    have hmB_eq : volume B = ENNReal.ofReal (δ ^ n) * V₁ := by
      simpa [B, finrank_euclidean_fin n] using
        (Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀ hδ_pos)
    have hw_A : ∫⁻ x in A, ENNReal.ofReal (w x) ≤
        volume A * ENNReal.ofReal (2 * C * w x₀) := by
      calc ∫⁻ x in A, ENNReal.ofReal (w x)
          ≤ ∫⁻ x in B, ENNReal.ofReal (w x) := lintegral_mono_set sdiff_subset
        _ ≤ volume B * ENNReal.ofReal (C * w x₀) := by
            have h1 := mul_le_mul_of_nonneg_left (havg_w hx₀ hδ_pos) (zero_le : 0 ≤ volume B)
            rwa [← mul_assoc, ENNReal.mul_inv_cancel hmB_pos.ne' hmB_top.ne, one_mul,
              ← ENNReal.ofReal_mul hC_pos.le] at h1
        _ ≤ (ENNReal.ofReal 2 * volume A) * ENNReal.ofReal (C * w x₀) := by
            gcongr
            calc volume B = 1 * volume B := (one_mul _).symm
              _ = (ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2 : ℝ)) * volume B := by
                  rw [← ENNReal.ofReal_mul (by norm_num)]
                  norm_num
              _ = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2 : ℝ) * volume B) := mul_assoc _ _ _
              _ ≤ ENNReal.ofReal 2 * volume A := by gcongr
        _ = volume A * ENNReal.ofReal (2 * C * w x₀) := by
            rw [mul_comm (ENNReal.ofReal 2), mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
            congr 2
            ring
    have hwp_A : volume A * ENNReal.ofReal ((2 * C * w x₀) ^ (-p₂)) ≤
        ∫⁻ x in A, ENNReal.ofReal (w x ^ (-p₂)) :=
      holder_rpow_neg_set_bound hn hmA_pos hmA_top hw_meas hw_pos hp₂0 (by positivity) hw_A
    have hker_A : ∀ᵐ x ∂(volume.restrict A),
        ENNReal.ofReal (c₁ * δ ^ (β - (n : ℝ)) * δ ^ (β * (1 - p₂))) *
            ENNReal.ofReal (w x ^ (-p₂)) ≤
          ENNReal.ofReal (‖x₀ - x‖ ^ (β - (n : ℝ)) * v x ^ (-p₂) * ‖x‖ ^ β) := by
      filter_upwards [ae_restrict_mem (measurableSet_ball.diff isClosed_closedBall.measurableSet),
        ae_restrict_of_ae ((volume : Measure (EuclideanSpace ℝ (Fin n))).ae_ne x₀)] with x hx hxx₀
      rcases hx with ⟨hxB, hxC₀⟩
      rw [mem_ball, dist_comm, dist_eq_norm] at hxB
      rw [mem_closedBall, dist_zero_right, not_le] at hxC₀
      have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      have hnx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hnx_hi : ‖x‖ ≤ (5 / 4 : ℝ) * δ := by
        have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
        rw [norm_sub_rev] at htri
        linarith
      have hpow_dist : δ ^ (β - (n : ℝ)) ≤ ‖x₀ - x‖ ^ (β - (n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 (sub_ne_zero.2 hxx₀.symm)) hxB.le
          (sub_nonpos.2 hβn.le)
      have hpow_nx : c₁ * δ ^ (β * (1 - p₂)) ≤ ‖x‖ ^ (β * (1 - p₂)) := by
        rcases le_or_gt 0 (1 - p₂) with hp21 | hp21
        · calc c₁ * δ ^ (β * (1 - p₂))
              ≤ (1 / 2 : ℝ) ^ (β * (1 - p₂)) * δ ^ (β * (1 - p₂)) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hδ_pos.le _)
            _ = (δ / 2) ^ (β * (1 - p₂)) := by
                rw [← Real.mul_rpow (by norm_num) hδ_pos.le]
                ring_nf
            _ ≤ ‖x‖ ^ (β * (1 - p₂)) :=
                Real.rpow_le_rpow (by positivity) hxC₀.le (mul_nonneg hβ0.le hp21)
        · calc c₁ * δ ^ (β * (1 - p₂))
              ≤ (5 / 4 : ℝ) ^ (β * (1 - p₂)) * δ ^ (β * (1 - p₂)) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hδ_pos.le _)
            _ = ((5 / 4 : ℝ) * δ) ^ (β * (1 - p₂)) := by
                rw [← Real.mul_rpow (by norm_num) hδ_pos.le]
            _ ≤ ‖x‖ ^ (β * (1 - p₂)) :=
                Real.rpow_le_rpow_of_nonpos hnx_pos hnx_hi
                  (mul_nonpos_of_nonneg_of_nonpos hβ0.le hp21.le)
      have hv_split : v x ^ (-p₂) * ‖x‖ ^ β = ‖x‖ ^ (β * (1 - p₂)) * w x ^ (-p₂) := by
        have hvx_eq : v x = ‖x‖ ^ β * w x := by
          simp only [w]
          rw [← mul_assoc, ← Real.rpow_add hnx_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        rw [hvx_eq, Real.mul_rpow (Real.rpow_nonneg hnx_pos.le _) (hw_pos x hx0).le,
          ← Real.rpow_mul hnx_pos.le, mul_right_comm, ← Real.rpow_add hnx_pos]
        congr 2
        ring
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc₁_pos.le (Real.rpow_nonneg hδ_pos.le _))
        (Real.rpow_nonneg hδ_pos.le _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc (‖x₀ - x‖ ^ (β - (n : ℝ))), hv_split]
      calc c₁ * δ ^ (β - (n : ℝ)) * δ ^ (β * (1 - p₂)) * w x ^ (-p₂)
          = (δ ^ (β - (n : ℝ)) * (c₁ * δ ^ (β * (1 - p₂)))) * w x ^ (-p₂) := by ring
        _ ≤ (‖x₀ - x‖ ^ (β - (n : ℝ)) * ‖x‖ ^ (β * (1 - p₂))) * w x ^ (-p₂) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hpow_dist hpow_nx
                (mul_nonneg hc₁_pos.le (Real.rpow_nonneg hδ_pos.le _))
                (Real.rpow_nonneg (norm_nonneg _) _))
              (Real.rpow_nonneg (hw_pos x hx0).le _)
        _ = ‖x₀ - x‖ ^ (β - (n : ℝ)) * (‖x‖ ^ (β * (1 - p₂)) * w x ^ (-p₂)) := by ring
    have henn : ENNReal.ofReal (K₁ * δ ^ γ) ≤ ENNReal.ofReal (u x₀) := by
      calc ENNReal.ofReal (K₁ * δ ^ γ)
          = ENNReal.ofReal (c₁ * δ ^ (β - (n : ℝ)) * δ ^ (β * (1 - p₂))) *
              ((ENNReal.ofReal (1 / 2 : ℝ) * volume B) *
                ENNReal.ofReal ((2 * C * w x₀) ^ (-p₂))) := by
            rw [hmB_eq, ← ENNReal.ofReal_toReal hV₁_lt.ne,
              ← ENNReal.ofReal_mul (pow_nonneg hδ_pos.le n),
              ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (mul_nonneg (by norm_num)
                (mul_nonneg (pow_nonneg hδ_pos.le n) ENNReal.toReal_nonneg)),
              ← ENNReal.ofReal_mul
                (mul_nonneg (mul_nonneg hc₁_pos.le (Real.rpow_nonneg hδ_pos.le _))
                  (Real.rpow_nonneg hδ_pos.le _))]
            congr 1
            have hδ_exp : δ ^ (β - (n : ℝ)) * δ ^ (β * (1 - p₂)) * (δ ^ n : ℝ) = δ ^ γ := by
              rw [← Real.rpow_natCast δ n, ← Real.rpow_add hδ_pos, ← Real.rpow_add hδ_pos]
              congr 1
              simp only [γ]
              ring
            calc K₁ * δ ^ γ
                = c₁ * (2 * C * w x₀) ^ (-p₂) * (1 / 2) * V₁.toReal *
                    (δ ^ (β - (n : ℝ)) * δ ^ (β * (1 - p₂)) * δ ^ n) := by rw [hδ_exp]
              _ = c₁ * δ ^ (β - (n : ℝ)) * δ ^ (β * (1 - p₂)) *
                    (1 / 2 * (δ ^ n * V₁.toReal) * (2 * C * w x₀) ^ (-p₂)) := by ring
        _ ≤ ENNReal.ofReal (c₁ * δ ^ (β - (n : ℝ)) * δ ^ (β * (1 - p₂))) *
              (volume A * ENNReal.ofReal ((2 * C * w x₀) ^ (-p₂))) := by gcongr
        _ ≤ ENNReal.ofReal (c₁ * δ ^ (β - (n : ℝ)) * δ ^ (β * (1 - p₂))) *
              ∫⁻ x in A, ENNReal.ofReal (w x ^ (-p₂)) := by gcongr
        _ ≤ ∫⁻ x in A,
              ENNReal.ofReal (‖x₀ - x‖ ^ (β - (n : ℝ)) * v x ^ (-p₂) * ‖x‖ ^ β) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono_ae hker_A
        _ ≤ ∫⁻ x : EuclideanSpace ℝ (Fin n),
              ENNReal.ofReal (‖x₀ - x‖ ^ (β - (n : ℝ)) * v x ^ (-p₂) * ‖x‖ ^ β) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (u x₀) := (heq1 x₀ hx₀).symm
    exact (ENNReal.ofReal_le_ofReal_iff hux₀.le).1 henn
  let δ : ℝ := max (4 * ‖x₀‖ + 1) (((u x₀ + 1) / K₁) ^ (1 / γ))
  have hcontra : u x₀ + 1 ≤ u x₀ :=
    (rpow_div_gt_of_le (by linarith) hK₁_pos hγ_pos (le_max_right _ _)).trans
      (hbound (lt_of_lt_of_le (by linarith) (le_max_left (4 * ‖x₀‖ + 1) _)))
  linarith

/-- Nonexistence of positive $L_{\mathrm{loc}}^\infty(\mathbb{R}^n \setminus \{0\})$
solutions to the reversed Herbst Euler–Lagrange integral system on `ℝⁿ` (`1 ≤ n`) whenever
either `β ≤ 0` and `0 < max p₁ p₂`, or `β < n` and `0 < p₁ ∨ (0 < p₂ ∧ p₂ < 2)`. -/
theorem no_pos_sol_reversed_el_of_beta_lt_n {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hreg : (β ≤ 0 ∧ 0 < max p₁ p₂) ∨ (β < (n : ℝ) ∧ (0 < p₁ ∨ (0 < p₂ ∧ p₂ < 2))))
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} :
    ¬ IsReversedHerbstELSolutionOn n β p₁ p₂ u v := by
  intro hsol
  rcases hreg with ⟨hβ, hmax⟩ | ⟨hβn, hp⟩
  · exact no_pos_sol_of_beta_le_zero hn hβ hmax hsol
  · rcases le_or_gt β 0 with hβ0 | hβ0
    · have hmax : 0 < max p₁ p₂ := by
        rcases hp with hp₁ | ⟨hp₂0, _⟩
        · exact lt_of_lt_of_le hp₁ (le_max_left p₁ p₂)
        · exact lt_of_lt_of_le hp₂0 (le_max_right p₁ p₂)
      exact no_pos_sol_of_beta_le_zero hn hβ0 hmax hsol
    · rcases hp with hp₁ | ⟨hp₂0, hp₂2⟩
      · exact no_pos_sol_of_zero_lt_beta_lt_n_of_pos_p₁ hn hβ0 hβn hp₁ hsol
      · exact no_pos_sol_of_zero_lt_beta_lt_n_of_pos_p₂_lt_two hn hβ0 hβn hp₂0 hp₂2 hsol

/-- Nonexistence of positive $L_{\mathrm{loc}}^\infty(\mathbb{R}^n \setminus \{0\})$
solutions to the reversed Herbst Euler–Lagrange integral system on `ℝⁿ` (`1 ≤ n`) when
`β < n` and `1 < p₁` (covering the Euler–Lagrange regime `p₁ = 1 / (1 - q') > 1`). -/
theorem no_pos_sol_reversed_el_of_beta_lt_n_of_gt_one {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ : β < (n : ℝ)) (hp₁ : 1 < p₁) {u v : EuclideanSpace ℝ (Fin n) → ℝ} :
    ¬ IsReversedHerbstELSolutionOn n β p₁ p₂ u v :=
  no_pos_sol_reversed_el_of_beta_lt_n hn (Or.inr ⟨hβ, Or.inl (by linarith)⟩)

end Nonexistence

/-! ### Part 3: Compiling 1D counterexample for `0 < β < n`, `p₁ ≤ 0`, `p₂ ≥ 2` -/

section Counterexample

private def finOneLineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ({ toLinearMap := LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
     norm_map' := fun t ↦ by
       rw [LinearMap.toSpanSingleton_apply, norm_smul, Real.norm_eq_abs,
         norm_euclidean_single, abs_one, mul_one] } :
      ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)).toLinearIsometryEquiv (by simp)

private lemma lintegral_finOne_scale (x : EuclideanSpace ℝ (Fin 1)) (hx : x ≠ 0)
    (F : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 1), F y =
      ENNReal.ofReal ‖x‖ * ∫⁻ t : ℝ, F (t • x) := by
  have hx0 : x 0 ≠ 0 := by
    intro h0
    apply hx
    ext i
    rw [Fin.eq_zero i]
    exact h0
  have hnorm : ‖x‖ = |x 0| := by
    have hsingle : x = EuclideanSpace.single (0 : Fin 1) (x 0) := by
      ext i
      rw [Fin.eq_zero i]
      simp [EuclideanSpace.single]
    conv_lhs => rw [hsingle]
    rw [norm_euclidean_single]
  have h1 : ∫⁻ y : EuclideanSpace ℝ (Fin 1), F y =
      ∫⁻ s : ℝ, F (finOneLineEquiv s) :=
    (finOneLineEquiv.measurePreserving.lintegral_comp_emb
      finOneLineEquiv.toHomeomorph.measurableEmbedding F).symm
  have hmap : (volume : Measure ℝ).map (fun t : ℝ ↦ x 0 * t) =
      ENNReal.ofReal |(x 0)⁻¹| • volume := by
    simpa [smul_eq_mul] using (Measure.map_addHaar_smul (volume : Measure ℝ) hx0)
  have h2 : ∫⁻ s : ℝ, F (finOneLineEquiv s) =
      ENNReal.ofReal |x 0| * ∫⁻ t : ℝ, F (finOneLineEquiv (x 0 * t)) := by
    have hemb : MeasurableEmbedding (fun t : ℝ ↦ x 0 * t) :=
      (Homeomorph.mulLeft₀ (x 0) hx0).measurableEmbedding
    have hmul_eq : ENNReal.ofReal |(x 0)⁻¹| *
        ∫⁻ s : ℝ, F (finOneLineEquiv s) =
          ∫⁻ t : ℝ, F (finOneLineEquiv (x 0 * t)) := by
      calc ENNReal.ofReal |(x 0)⁻¹| * ∫⁻ s : ℝ, F (finOneLineEquiv s)
          = ∫⁻ s : ℝ, F (finOneLineEquiv s) ∂(ENNReal.ofReal |(x 0)⁻¹| • volume) := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ = ∫⁻ s : ℝ, F (finOneLineEquiv s) ∂(volume.map (fun t : ℝ ↦ x 0 * t)) := by
            rw [hmap]
        _ = ∫⁻ t : ℝ, F (finOneLineEquiv (x 0 * t)) :=
            hemb.lintegral_map _
    have habs_pos : 0 < ENNReal.ofReal |x 0| := ENNReal.ofReal_pos.2 (abs_pos.2 hx0)
    have hinv_eq : ENNReal.ofReal |(x 0)⁻¹| = (ENNReal.ofReal |x 0|)⁻¹ := by
      rw [abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.2 hx0)]
    calc ∫⁻ s : ℝ, F (finOneLineEquiv s)
        = ENNReal.ofReal |x 0| *
            (ENNReal.ofReal |(x 0)⁻¹| * ∫⁻ s : ℝ, F (finOneLineEquiv s)) := by
          rw [hinv_eq, ← mul_assoc,
            ENNReal.mul_inv_cancel habs_pos.ne' ENNReal.ofReal_ne_top, one_mul]
      _ = ENNReal.ofReal |x 0| * ∫⁻ t : ℝ, F (finOneLineEquiv (x 0 * t)) := by
          rw [hmul_eq]
  have h3 : ∀ t : ℝ, finOneLineEquiv (x 0 * t) = t • x := by
    intro t
    ext i
    rw [Fin.eq_zero i]
    simp [finOneLineEquiv, LinearIsometry.toLinearIsometryEquiv_apply,
      LinearMap.toSpanSingleton_apply, EuclideanSpace.single, mul_comm]
  rw [h1, h2, hnorm]
  simp_rw [h3]

private lemma integrable_counterexample_kernel :
    Integrable (fun t : ℝ ↦ |1 - t| ^ (-2 / 3 : ℝ) * |t| ^ (-1 / 2 : ℝ)) volume := by
  let φ : ℝ → ℝ := fun t ↦ |1 - t| ^ (-2 / 3 : ℝ) * |t| ^ (-1 / 2 : ℝ)
  have hφ_meas : AEStronglyMeasurable φ volume :=
    ((((continuous_const.sub continuous_id).abs.measurable).pow_const _).mul
      ((continuous_abs.measurable).pow_const _)).aestronglyMeasurable
  have h1 : IntegrableOn φ (Icc (-2 : ℝ) (1 / 2)) volume := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) ^ (-2 / 3 : ℝ) * ‖t‖ ^ (-1 / 2 : ℝ))
        (ball (0 : ℝ) 3) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (mu := volume) (by norm_num)).const_mul _
    refine (hdom.mono_set (fun t ht ↦ ?_)).mono' (hφ_meas.restrict) ?_
    · rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg t) _)
      exact Real.rpow_le_rpow_of_nonpos (by norm_num)
        (le_trans (by linarith [ht.2]) (le_abs_self (1 - t))) (by norm_num)
  have h2 : IntegrableOn φ (Ioc (1 / 2 : ℝ) 2) volume := by
    have hdom : IntegrableOn (fun t : ℝ ↦ ‖(1 : ℝ) - t‖ ^ (-2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (-1 / 2 : ℝ))
        (ball (1 : ℝ) 2) volume :=
      (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (by norm_num) 1).mul_const _
    refine (hdom.mono_set (fun t ht ↦ ?_)).mono' (hφ_meas.restrict) ?_
    · rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      exact Real.rpow_le_rpow_of_nonpos (by norm_num)
        (le_trans ht.1.le (le_abs_self t)) (by norm_num)
  have h3 : IntegrableOn φ (closedBall (0 : ℝ) 2)ᶜ volume := by
    have hdom_base : IntegrableOn (fun t : ℝ ↦ ‖t‖ ^ (-7 / 6 : ℝ)) (closedBall (0 : ℝ) 2)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) (by norm_num)).2
        (by norm_num)
    refine (hdom_base.const_mul ((2 : ℝ) ^ (2 / 3 : ℝ))).mono' (hφ_meas.restrict) ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with t ht
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)), Real.norm_eq_abs]
    have ht_pos : 0 < |t| := lt_trans zero_lt_two ht
    have h1t : |t| / 2 ≤ |1 - t| := by
      have htri : |t| ≤ |t - 1| + |(1 : ℝ)| := by
        simpa [sub_add_cancel] using abs_add_le (t - 1) 1
      rw [abs_sub_comm] at htri
      norm_num at htri
      linarith
    have hpow1 : |1 - t| ^ (-2 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * |t| ^ (-2 / 3 : ℝ) := by
      calc |1 - t| ^ (-2 / 3 : ℝ)
          ≤ (|t| / 2) ^ (-2 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (half_pos ht_pos) h1t (by norm_num)
        _ = (2 : ℝ) ^ (2 / 3 : ℝ) * |t| ^ (-2 / 3 : ℝ) := by
            rw [div_eq_mul_inv, Real.mul_rpow ht_pos.le (inv_nonneg.2 two_pos.le),
              Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, mul_comm]
            norm_num
    calc |1 - t| ^ (-2 / 3 : ℝ) * |t| ^ (-1 / 2 : ℝ)
        ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) * |t| ^ (-2 / 3 : ℝ)) * |t| ^ (-1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hpow1 (Real.rpow_nonneg ht_pos.le _)
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * |t| ^ (-7 / 6 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add ht_pos]
          norm_num
  have hcb : Icc (-2 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) 2 = closedBall (0 : ℝ) 2 := by
    ext t
    simp only [mem_union, mem_Icc, mem_Ioc, mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_le]
    constructor
    · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩) <;> constructor <;> linarith
    · rintro ⟨hlo, hhi⟩
      rcases le_or_gt t (1 / 2) with h | h
      · exact Or.inl ⟨hlo, h⟩
      · exact Or.inr ⟨h, hhi⟩
  have h12 : IntegrableOn φ (closedBall (0 : ℝ) 2) volume := by
    rw [← hcb]
    exact h1.union h2
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : ℝ) 2)]
  exact h12.union h3

private lemma counterexample_const_pos :
    0 < ∫ t : ℝ, |1 - t| ^ (-2 / 3 : ℝ) * |t| ^ (-1 / 2 : ℝ) := by
  let φ : ℝ → ℝ := fun t ↦ |1 - t| ^ (-2 / 3 : ℝ) * |t| ^ (-1 / 2 : ℝ)
  have hnn : 0 ≤ φ := fun t ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  let c : ℝ := (2 : ℝ) ^ (-2 / 3 : ℝ) * (3 : ℝ) ^ (-1 / 2 : ℝ)
  have hc_pos : 0 < c :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hlb : ∀ t ∈ Ioo (2 : ℝ) 3, c ≤ φ t := by
    intro t ht
    have h1t_pos : 0 < |1 - t| := abs_pos.2 (by linarith [ht.1])
    have h1t_le : |1 - t| ≤ 2 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have ht_pos : 0 < |t| := abs_pos.2 (by linarith [ht.1])
    have ht_le : |t| ≤ 3 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos h1t_pos h1t_le (by norm_num))
      (Real.rpow_le_rpow_of_nonpos ht_pos ht_le (by norm_num))
      (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg h1t_pos.le _)
  have hint_ioo : IntegrableOn φ (Ioo (2 : ℝ) 3) volume :=
    integrable_counterexample_kernel.integrableOn
  have hint_c : IntegrableOn (fun _ : ℝ ↦ c) (Ioo (2 : ℝ) 3) volume :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hset : c ≤ ∫ t in Ioo (2 : ℝ) 3, φ t := by
    have hmono := setIntegral_mono_on hint_c hint_ioo measurableSet_Ioo hlb
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo] at hmono
    norm_num at hmono
    exact hmono
  exact lt_of_lt_of_le hc_pos (hset.trans (setIntegral_le_integral
    integrable_counterexample_kernel (Filter.Eventually.of_forall hnn)))

/-- Counterexample showing that `β < n` and `0 < max p₁ p₂` alone do not rule out positive
$L_{\mathrm{loc}}^\infty(\mathbb{R}^n \setminus \{0\})$ solutions when `0 < β < n` and
`p₁ ≤ 0` with `p₂ ≥ 2`: on `EuclideanSpace ℝ (Fin 1)` with `β = 1 / 3 < 1`, `p₁ = -3`, and
`p₂ = 5`, explicit homogeneous power-law functions solve the reversed Herbst Euler–Lagrange
system. -/
theorem exists_pos_sol_reversed_el_beta_lt_n_counterexample :
    let β : ℝ := 1 / 3
    let p₁ : ℝ := -3
    let p₂ : ℝ := 5
    β < (1 : ℕ) ∧ 0 < max p₁ p₂ ∧
      ∃ u v : EuclideanSpace ℝ (Fin 1) → ℝ,
        IsReversedHerbstELSolutionOn 1 β p₁ p₂ u v := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  let C₀ : ℝ := ∫ t : ℝ, |1 - t| ^ (-2 / 3 : ℝ) * |t| ^ (-1 / 2 : ℝ)
  have hC₀_pos : 0 < C₀ := counterexample_const_pos
  have hC₀_enn : ∫⁻ t : ℝ, ENNReal.ofReal (|1 - t| ^ (-2 / 3 : ℝ) * |t| ^ (-1 / 2 : ℝ)) =
      ENNReal.ofReal C₀ :=
    (ofReal_integral_eq_lintegral_ofReal integrable_counterexample_kernel
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))).symm
  let u : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ if x = 0 then 0 else C₀ ^ (-1 / 4 : ℝ) * ‖x‖ ^ (-1 / 6 : ℝ)
  let v : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ if x = 0 then 0 else C₀ ^ (1 / 4 : ℝ) * ‖x‖ ^ (1 / 6 : ℝ)
  refine ⟨u, v, ?_⟩
  rw [isReversedHerbstELSolutionOn_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [u, hx, ↓reduceIte]
    exact mul_pos (Real.rpow_pos_of_pos hC₀_pos _)
      (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _)
  · intro x hx
    simp only [v, hx, ↓reduceIte]
    exact mul_pos (Real.rpow_pos_of_pos hC₀_pos _)
      (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _)
  · refine MemLocLpTop.of_continuousOn ?_
    have hcont : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ C₀ ^ (-1 / 4 : ℝ) * ‖x‖ ^ (-1 / 6 : ℝ))
        {(0 : EuclideanSpace ℝ (Fin 1))}ᶜ :=
      continuous_const.continuousOn.mul
        (continuous_norm.continuousOn.rpow_const fun x hx ↦ Or.inl (norm_ne_zero_iff.2 hx))
    exact hcont.congr fun x hx ↦ ite_eq_right_iff.2 fun h ↦ absurd h hx
  · refine MemLocLpTop.of_continuousOn ?_
    have hcont : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ C₀ ^ (1 / 4 : ℝ) * ‖x‖ ^ (1 / 6 : ℝ))
        {(0 : EuclideanSpace ℝ (Fin 1))}ᶜ :=
      continuous_const.continuousOn.mul
        (continuous_norm.continuousOn.rpow_const fun x hx ↦ Or.inl (norm_ne_zero_iff.2 hx))
    exact hcont.congr fun x hx ↦ ite_eq_right_iff.2 fun h ↦ absurd h hx
  · intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [lintegral_finOne_scale x hx]
    have hae : (fun t : ℝ ↦
        ENNReal.ofReal (‖x - t • x‖ ^ ((1 / 3 : ℝ) - (1 : ℕ)) * v (t • x) ^ (-(5 : ℝ)) *
          ‖t • x‖ ^ (1 / 3 : ℝ))) =ᵐ[volume]
        fun t : ℝ ↦
          ENNReal.ofReal (C₀ ^ (-5 / 4 : ℝ) * ‖x‖ ^ (-7 / 6 : ℝ)) *
            ENNReal.ofReal (|1 - t| ^ (-2 / 3 : ℝ) * |t| ^ (-1 / 2 : ℝ)) := by
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht
      have htx : t • x ≠ 0 := smul_ne_zero ht hx
      have ht_abs : 0 < |t| := abs_pos.2 ht
      have hsub_norm : ‖x - t • x‖ = |1 - t| * ‖x‖ := by
        have hvec : x - t • x = (1 - t) • x := by rw [sub_smul, one_smul]
        rw [hvec, norm_smul, Real.norm_eq_abs]
      have hmul_norm : ‖t • x‖ = |t| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC₀_pos.le _)
        (Real.rpow_nonneg hnx.le _))]
      congr 1
      simp only [v, htx, ↓reduceIte, Nat.cast_one, hsub_norm, hmul_norm]
      rw [Real.mul_rpow (abs_nonneg _) hnx.le,
        Real.mul_rpow (abs_nonneg _) hnx.le,
        Real.mul_rpow (Real.rpow_nonneg hC₀_pos.le _)
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hnx.le _)),
        Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hnx.le _),
        ← Real.rpow_mul hC₀_pos.le, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hnx.le,
        Real.mul_rpow (abs_nonneg _) hnx.le]
      have h13 : (1 / 3 : ℝ) - 1 = -2 / 3 := by norm_num
      have hc_exp : (1 / 4 : ℝ) * (-5 : ℝ) = -5 / 4 := by norm_num
      rw [h13, hc_exp]
      have hx_comb : ‖x‖ ^ (-2 / 3 : ℝ) * ‖x‖ ^ ((1 / 6 : ℝ) * (-5 : ℝ)) * ‖x‖ ^ (1 / 3 : ℝ) =
          ‖x‖ ^ (-7 / 6 : ℝ) := by
        rw [← Real.rpow_add hnx, ← Real.rpow_add hnx]
        congr 1
        norm_num
      have ht_comb : |t| ^ ((1 / 6 : ℝ) * (-5 : ℝ)) * |t| ^ (1 / 3 : ℝ) = |t| ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_add ht_abs]
        congr 1
        norm_num
      calc |1 - t| ^ (-2 / 3 : ℝ) * ‖x‖ ^ (-2 / 3 : ℝ) *
              (C₀ ^ (-5 / 4 : ℝ) * (|t| ^ ((1 / 6 : ℝ) * (-5 : ℝ)) *
                ‖x‖ ^ ((1 / 6 : ℝ) * (-5 : ℝ)))) *
              (|t| ^ (1 / 3 : ℝ) * ‖x‖ ^ (1 / 3 : ℝ))
          = C₀ ^ (-5 / 4 : ℝ) *
              (‖x‖ ^ (-2 / 3 : ℝ) * ‖x‖ ^ ((1 / 6 : ℝ) * (-5 : ℝ)) * ‖x‖ ^ (1 / 3 : ℝ)) *
              (|1 - t| ^ (-2 / 3 : ℝ) * (|t| ^ ((1 / 6 : ℝ) * (-5 : ℝ)) * |t| ^ (1 / 3 : ℝ))) := by
            ring
        _ = C₀ ^ (-5 / 4 : ℝ) * ‖x‖ ^ (-7 / 6 : ℝ) *
              (|1 - t| ^ (-2 / 3 : ℝ) * |t| ^ (-1 / 2 : ℝ)) := by
            rw [hx_comb, ht_comb]
    rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hC₀_enn,
      ← mul_assoc, ← ENNReal.ofReal_mul hnx.le,
      ← ENNReal.ofReal_mul (mul_nonneg hnx.le
        (mul_nonneg (Real.rpow_nonneg hC₀_pos.le _) (Real.rpow_nonneg hnx.le _)))]
    simp only [u, hx, ↓reduceIte]
    congr 1
    symm
    calc ‖x‖ * (C₀ ^ (-5 / 4 : ℝ) * ‖x‖ ^ (-7 / 6 : ℝ)) * C₀
        = (C₀ ^ (-5 / 4 : ℝ) * C₀ ^ (1 : ℝ)) * (‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (-7 / 6 : ℝ)) := by
          rw [Real.rpow_one, Real.rpow_one]
          ring
      _ = C₀ ^ (-1 / 4 : ℝ) * ‖x‖ ^ (-1 / 6 : ℝ) := by
          rw [← Real.rpow_add hC₀_pos, ← Real.rpow_add hnx]
          norm_num
  · intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [lintegral_finOne_scale x hx]
    have hae : (fun t : ℝ ↦
        ENNReal.ofReal (‖x - t • x‖ ^ ((1 / 3 : ℝ) - (1 : ℕ)) * u (t • x) ^ (-(-3 : ℝ)) *
          ‖x‖ ^ (1 / 3 : ℝ))) =ᵐ[volume]
        fun t : ℝ ↦
          ENNReal.ofReal (C₀ ^ (-3 / 4 : ℝ) * ‖x‖ ^ (-5 / 6 : ℝ)) *
            ENNReal.ofReal (|1 - t| ^ (-2 / 3 : ℝ) * |t| ^ (-1 / 2 : ℝ)) := by
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht
      have htx : t • x ≠ 0 := smul_ne_zero ht hx
      have hsub_norm : ‖x - t • x‖ = |1 - t| * ‖x‖ := by
        have hvec : x - t • x = (1 - t) • x := by rw [sub_smul, one_smul]
        rw [hvec, norm_smul, Real.norm_eq_abs]
      have hmul_norm : ‖t • x‖ = |t| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC₀_pos.le _)
        (Real.rpow_nonneg hnx.le _))]
      congr 1
      simp only [u, htx, ↓reduceIte, Nat.cast_one, hsub_norm, hmul_norm]
      rw [Real.mul_rpow (abs_nonneg _) hnx.le,
        Real.mul_rpow (abs_nonneg _) hnx.le,
        Real.mul_rpow (Real.rpow_nonneg hC₀_pos.le _)
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hnx.le _)),
        Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hnx.le _),
        ← Real.rpow_mul hC₀_pos.le, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hnx.le]
      have h13 : (1 / 3 : ℝ) - 1 = -2 / 3 := by norm_num
      have hc_exp : (-1 / 4 : ℝ) * -(-3 : ℝ) = -3 / 4 := by norm_num
      have ht_exp : (-1 / 6 : ℝ) * -(-3 : ℝ) = -1 / 2 := by norm_num
      rw [h13, hc_exp, ht_exp]
      have hx_comb : ‖x‖ ^ (-2 / 3 : ℝ) * ‖x‖ ^ (-1 / 2 : ℝ) * ‖x‖ ^ (1 / 3 : ℝ) =
          ‖x‖ ^ (-5 / 6 : ℝ) := by
        rw [← Real.rpow_add hnx, ← Real.rpow_add hnx]
        congr 1
        norm_num
      calc |1 - t| ^ (-2 / 3 : ℝ) * ‖x‖ ^ (-2 / 3 : ℝ) *
              (C₀ ^ (-3 / 4 : ℝ) * (|t| ^ (-1 / 2 : ℝ) * ‖x‖ ^ (-1 / 2 : ℝ))) *
              ‖x‖ ^ (1 / 3 : ℝ)
          = C₀ ^ (-3 / 4 : ℝ) * (‖x‖ ^ (-2 / 3 : ℝ) * ‖x‖ ^ (-1 / 2 : ℝ) * ‖x‖ ^ (1 / 3 : ℝ)) *
              (|1 - t| ^ (-2 / 3 : ℝ) * |t| ^ (-1 / 2 : ℝ)) := by ring
        _ = C₀ ^ (-3 / 4 : ℝ) * ‖x‖ ^ (-5 / 6 : ℝ) *
              (|1 - t| ^ (-2 / 3 : ℝ) * |t| ^ (-1 / 2 : ℝ)) := by rw [hx_comb]
    rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hC₀_enn,
      ← mul_assoc, ← ENNReal.ofReal_mul hnx.le,
      ← ENNReal.ofReal_mul (mul_nonneg hnx.le
        (mul_nonneg (Real.rpow_nonneg hC₀_pos.le _) (Real.rpow_nonneg hnx.le _)))]
    simp only [v, hx, ↓reduceIte]
    congr 1
    symm
    calc ‖x‖ * (C₀ ^ (-3 / 4 : ℝ) * ‖x‖ ^ (-5 / 6 : ℝ)) * C₀
        = (C₀ ^ (-3 / 4 : ℝ) * C₀ ^ (1 : ℝ)) * (‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (-5 / 6 : ℝ)) := by
          rw [Real.rpow_one, Real.rpow_one]
          ring
      _ = C₀ ^ (1 / 4 : ℝ) * ‖x‖ ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_add hC₀_pos, ← Real.rpow_add hnx]
          norm_num

end Counterexample

end Papers.arxiv_2607_05928

end
