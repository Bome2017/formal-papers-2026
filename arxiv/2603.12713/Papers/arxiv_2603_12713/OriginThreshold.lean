module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, Shihan Ban,
   "From Microscopic Damage to Macroscopic Games: A Dimensionality Reduction of Stem Cell
   Homeostasis", arXiv:2603.12713, https://arxiv.org/abs/2603.12713. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Bendixson
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2603_12713.Feedback

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Planar Dynamics: Reflection Extension and Origin Extinction--Growth Threshold

Formalization of Section 5.1 (extinction--growth threshold at the origin) of `arXiv:2603.12713`,
together with `C^1` reflection extensions and Hill-map derivative lemmas, inside
`namespace Papers.«arxiv-2603.12713»`.

## Main declarations

* `reflNonnegExtend`, `hasDerivAt_reflNonnegExtend_zero`, `contDiff_reflNonnegExtend`:
  `C^1` odd-plus-constant reflection extension from `[0, ∞)` to `ℝ`.
* `deriv_hillMap`, `deriv_hillMap_neg`, `tendsto_deriv_hillMap_zero`,
  `contDiffOn_Ioi_toFeedback_*`, `hasDerivWithinAt_toFeedback_*_zero`,
  `deriv_toFeedback_λP_neg`, `deriv_toFeedback_λR_neg`: `C^1` regularity and derivative limits for
  admissible Hill feedback families.
* `originJacobian`, `originJacobian_trace`, `originJacobian_det`, `dpCrit`,
  `reducedFieldOriginExt`, `hasFDerivAt_reducedFieldOriginExt_zero`,
  `contDiff_reducedFieldOriginExt`, `origin_extinction_regime`, `origin_threshold_regime`,
  `origin_growth_regime`: open-loop Jacobian at `(0, 0)`, critical threshold
  `Δp_crit = -λ_R(0) / δ`, local asymptotic stability (`Δp < Δp_crit`), zero-eigenvalue threshold
  (`Δp = Δp_crit`), hyperbolic saddle manifolds (`Δp > Δp_crit`), and concrete Hill witnesses.

## Source correspondence

* `subsec:threshold_origin` (`eq:Jac_origin`, `eq:tr_det_origin`, `eq:dpcrit`,
  `thm:extinction_growth`): `originJacobian`, `originJacobian_trace`, `originJacobian_det`,
  `dpCrit`, `reducedFieldOriginExt`, `origin_extinction_regime`, `origin_threshold_regime`,
  `origin_growth_regime`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_12713

open Filter Matrix Metric Set Topology
open scoped NNReal

/-! ### Reflection Extension and Hill Derivative Helpers -/

section ReflectionAndHill

/-- `C^1` odd-plus-constant reflection extension of `f : ℝ → ℝ` from `[0, ∞)` to `ℝ`:
`f x` for `0 ≤ x` and `2 * f 0 - f (-x)` for `x < 0`. -/
noncomputable def reflNonnegExtend (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then f x else 2 * f 0 - f (-x)

/-- Definitional unfolding of `reflNonnegExtend`. -/
theorem reflNonnegExtend_def (f : ℝ → ℝ) (x : ℝ) :
    reflNonnegExtend f x = if 0 ≤ x then f x else 2 * f 0 - f (-x) := rfl

/-- Agreement of `reflNonnegExtend f` with `f` on `[0, ∞)`. -/
@[simp, grind =] theorem reflNonnegExtend_of_nonneg (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    reflNonnegExtend f x = f x := ite_eq_left hx

/-- Value of `reflNonnegExtend f` at `0`. -/
theorem reflNonnegExtend_zero (f : ℝ → ℝ) : reflNonnegExtend f 0 = f 0 := ite_eq_left le_rfl

/-- Formula for `reflNonnegExtend f` on `(-∞, 0)`. -/
theorem reflNonnegExtend_of_neg (f : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    reflNonnegExtend f x = 2 * f 0 - f (-x) := ite_eq_right (not_le.mpr hx)

/-- If `f` has right-hand derivative `f'` on `[0, ∞)` at `0`, then `reflNonnegExtend f` has
two-sided derivative `f'` at `0`. -/
theorem hasDerivAt_reflNonnegExtend_zero {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivWithinAt f f' (Ici 0) 0) : HasDerivAt (reflNonnegExtend f) f' 0 := by
  have hpos := hf.congr (fun _ hx ↦ reflNonnegExtend_of_nonneg f hx) (reflNonnegExtend_zero f)
  have hf0 : HasDerivWithinAt f f' (Ici 0) (-0) := by simpa only [neg_zero] using hf
  have hcomp := hf0.comp 0 (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt
    fun _ hx ↦ neg_nonneg.mpr (mem_Iic.mp hx)
  have hneg : HasDerivWithinAt (reflNonnegExtend f) f' (Iic 0) 0 := by
    refine ((hcomp.const_sub (2 * f 0)).congr_deriv (by ring)).congr (fun x hx ↦ ?_)
      (by simp; ring)
    rcases hx.eq_or_lt with rfl | hx_lt
    · simp; ring
    · exact reflNonnegExtend_of_neg f hx_lt
  rw [← hasDerivWithinAt_univ, show (univ : Set ℝ) = Ici 0 ∪ Iic 0 by ext x; simp]
  exact hpos.union hneg
/-- If `f` is `C^1` on `(0, ∞)`, has right derivative `f'` on `[0, ∞)` at `0`, and its derivative
approaches `f'` from the right at `0`, then `reflNonnegExtend f` is globally `C^1` on `ℝ`. -/
theorem contDiff_reflNonnegExtend {f : ℝ → ℝ} {f' : ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ioi 0)) (hf_zero : HasDerivWithinAt f f' (Ici 0) 0)
    (hf_lim : Tendsto (deriv f) (𝓝[>] 0) (𝓝 f')) : ContDiff ℝ 1 (reflNonnegExtend f) := by
  let g := reflNonnegExtend f
  let g' : ℝ → ℝ := fun x ↦ if x = 0 then f' else if 0 < x then deriv f x else deriv f (-x)
  have hf_diff := hf_c1.differentiableOn one_ne_zero
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hf_at := ((hf_diff (-x) (neg_pos.mpr hx)).differentiableAt
        (Ioi_mem_nhds (neg_pos.mpr hx))).hasDerivAt
      have hrefl : HasDerivAt (fun y : ℝ ↦ 2 * f 0 - f (-y)) (deriv f (-x)) x := by
        simpa using ((hf_at.comp x (hasDerivAt_id x).neg).const_sub (2 * f 0)).congr_deriv (by ring)
      rw [show g' x = deriv f (-x) by simp [g', hx.ne, not_lt.mpr hx.le]]
      exact hrefl.congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ reflNonnegExtend_of_neg f hy)
    · rw [show g' 0 = f' by simp [g']]; exact hasDerivAt_reflNonnegExtend_zero hf_zero
    · rw [show g' x = deriv f x by simp [g', hx.ne', hx]]
      exact ((hf_diff x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ reflNonnegExtend_of_nonneg f hy.le)
  have hg'_cont : Continuous g' := by
    have hf'_cont := hf_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    rw [continuous_iff_continuousAt]; intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · refine (((hf'_cont (-x) (neg_pos.mpr hx)).continuousAt
          (Ioi_mem_nhds (neg_pos.mpr hx))).comp (continuousAt_neg (x := x))).congr ?_
      exact eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ by
        have hy0 : y < 0 := hy; simp [g', hy0.ne, not_lt.mpr hy0.le]
    · have hgt : ContinuousWithinAt g' (Ioi 0) 0 := by
        rw [ContinuousWithinAt, show g' 0 = f' by simp [g']]
        exact hf_lim.congr' <| eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
          have hy0 : 0 < y := hy; simp [g', hy0.ne', hy0]
      have hneg_t : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa only [neg_zero] using
            (continuous_neg.continuousWithinAt (s := Iio (0 : ℝ)) (x := 0)).tendsto,
          eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ neg_pos.mpr hx⟩
      have hlt : ContinuousWithinAt g' (Iio 0) 0 := by
        rw [ContinuousWithinAt, show g' 0 = f' by simp [g']]
        exact (hf_lim.comp hneg_t).congr' <| eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
          have hy0 : y < 0 := hy; simp [g', hy0.ne, not_lt.mpr hy0.le]
      exact continuousAt_iff_continuous_left'_right'.mpr ⟨hlt, hgt⟩
    · refine ((hf'_cont x hx).continuousAt (Ioi_mem_nhds hx)).congr ?_
      exact eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
        have hy0 : 0 < y := hy; simp [g', hy0.ne', hy0]
  exact contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hg_deriv x).differentiableAt,
    (funext fun x ↦ (hg_deriv x).deriv) ▸ hg'_cont⟩

/-- Exact derivative of `hillMap a k m` at `x > 0` for `k > 0`. -/
theorem deriv_hillMap {a k m x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    deriv (hillMap a k m) x = -a * m * k ^ m * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2 :=
  (hasDerivAt_hillMap hk hx).deriv

/-- Strict negativity of `deriv (hillMap a k m) x` at `x > 0` for `0 < a`, `0 < k`, `0 < m`. -/
theorem deriv_hillMap_neg {a k m x : ℝ} (ha : 0 < a) (hk : 0 < k) (hm : 0 < m) (hx : 0 < x) :
    deriv (hillMap a k m) x < 0 := by
  rw [deriv_hillMap hk hx]; have := Real.rpow_pos_of_pos hk m
  have := Real.rpow_pos_of_pos hx (m - 1); have := Real.rpow_nonneg (mul_nonneg hk.le hx.le) m
  rw [show -a * m * k ^ m * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2 =
      -(a * m * k ^ m * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2) by ring]
  exact neg_neg_of_pos (by positivity)

/-- Right-hand limit of `deriv (hillMap a k m)` at `0` matches the right derivative
`if m = 1 then -a * k else 0` for `0 < k` and `1 ≤ m`. -/
theorem tendsto_deriv_hillMap_zero {a k m : ℝ} (hk : 0 < k) (hm : 1 ≤ m) :
    Tendsto (deriv (hillMap a k m)) (𝓝[>] 0) (𝓝 (if m = 1 then -a * k else 0)) := by
  refine Tendsto.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦
    (deriv_hillMap hk hx).symm) ?_
  have hden_lim : Tendsto (fun x : ℝ ↦ (1 + (k * x) ^ m) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hkx : Tendsto (fun x : ℝ ↦ k * x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, id_eq] using (tendsto_const_nhds (x := k)).mul
        (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    have hrpow :=
      (Real.continuousAt_rpow_const 0 m (Or.inr (zero_le_one.trans hm))).tendsto.comp hkx
    rw [Real.zero_rpow (by linarith)] at hrpow
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hrpow).pow 2
  by_cases hm1 : m = 1
  · subst hm1; simp only [↓reduceIte, sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
    have hdiv : Tendsto (fun x : ℝ ↦ -a * k / (1 + (k * x) ^ (1 : ℝ)) ^ 2)
        (𝓝[>] 0) (𝓝 (-a * k / 1)) := (tendsto_const_nhds (x := -a * k)).div hden_lim one_ne_zero
    rw [div_one] at hdiv; exact hdiv.congr fun x ↦ by simp [Real.rpow_one]
  · simp only [hm1, ↓reduceIte]
    have hm_sub_pos : 0 < m - 1 := sub_pos.mpr (lt_of_le_of_ne hm (Ne.symm hm1))
    have hx_pow := (Real.continuousAt_rpow_const 0 (m - 1) (Or.inr hm_sub_pos.le)).tendsto.comp
      (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    rw [Real.zero_rpow hm_sub_pos.ne'] at hx_pow
    have hnum_lim : Tendsto (fun x : ℝ ↦ (-a * m * k ^ m) * x ^ (m - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -a * m * k ^ m)).mul hx_pow
    have hdiv : Tendsto (fun x : ℝ ↦ (-a * m * k ^ m) * x ^ (m - 1) / (1 + (k * x) ^ m) ^ 2)
        (𝓝[>] 0) (𝓝 (0 / 1)) := hnum_lim.div hden_lim one_ne_zero
    rw [zero_div] at hdiv; exact hdiv.congr fun x ↦ by ring

section HillFeedbackHelpers
variable (c : HillCoeffs) [hc : IsAdmissibleHill c]
/-- `C^1` regularity of `c.toFeedback.p₁` on `(0, ∞)`. -/
theorem contDiffOn_Ioi_toFeedback_p₁ : ContDiffOn ℝ 1 c.toFeedback.p₁ (Ioi 0) := by
  rw [HillCoeffs.toFeedback_p₁]; exact (contDiffOn_Ioi_hillMap hc.k₁_pos.le).of_le le_top
/-- `C^1` regularity of `c.toFeedback.p₂` on `(0, ∞)`. -/
theorem contDiffOn_Ioi_toFeedback_p₂ : ContDiffOn ℝ 1 c.toFeedback.p₂ (Ioi 0) := by
  rw [HillCoeffs.toFeedback_p₂]; exact (contDiffOn_Ioi_hillMap hc.k₂_pos.le).of_le le_top
/-- `C^1` regularity of `c.toFeedback.λP` on `(0, ∞)`. -/
theorem «contDiffOn_Ioi_toFeedback_λP» : ContDiffOn ℝ 1 c.toFeedback.«λP» (Ioi 0) := by
  rw [HillCoeffs.«toFeedback_λP»]; exact (contDiffOn_Ioi_hillMap hc.k₃_pos.le).of_le le_top
/-- `C^1` regularity of `c.toFeedback.λR` on `(0, ∞)`. -/
theorem «contDiffOn_Ioi_toFeedback_λR» : ContDiffOn ℝ 1 c.toFeedback.«λR» (Ioi 0) := by
  rw [HillCoeffs.«toFeedback_λR»]; exact (contDiffOn_Ioi_hillMap hc.k₄_pos.le).of_le le_top
/-- Right-hand derivative of `c.toFeedback.p₁` at `0` on `[0, ∞)`. -/
theorem hasDerivWithinAt_toFeedback_p₁_zero :
    HasDerivWithinAt c.toFeedback.p₁ (if c.m₁ = 1 then -c.pHat₁ * c.k₁ else 0) (Ici 0) 0 := by
  rw [HillCoeffs.toFeedback_p₁]; exact hasDerivWithinAt_hillMap_zero hc.one_le_m₁
/-- Right-hand derivative of `c.toFeedback.p₂` at `0` on `[0, ∞)`. -/
theorem hasDerivWithinAt_toFeedback_p₂_zero :
    HasDerivWithinAt c.toFeedback.p₂ (if c.m₂ = 1 then -c.pHat₂ * c.k₂ else 0) (Ici 0) 0 := by
  rw [HillCoeffs.toFeedback_p₂]; exact hasDerivWithinAt_hillMap_zero hc.one_le_m₂
/-- Right-hand derivative of `c.toFeedback.λP` at `0` on `[0, ∞)`. -/
theorem «hasDerivWithinAt_toFeedback_λP_zero» : HasDerivWithinAt c.toFeedback.«λP»
    (if c.m₃ = 1 then -c.«λHatP» * c.k₃ else 0) (Ici 0) 0 := by
  rw [HillCoeffs.«toFeedback_λP»]; exact hasDerivWithinAt_hillMap_zero hc.one_le_m₃
/-- Right-hand derivative of `c.toFeedback.λR` at `0` on `[0, ∞)`. -/
theorem «hasDerivWithinAt_toFeedback_λR_zero» : HasDerivWithinAt c.toFeedback.«λR»
    (if c.m₄ = 1 then -c.«λHatR» * c.k₄ else 0) (Ici 0) 0 := by
  rw [HillCoeffs.«toFeedback_λR»]; exact hasDerivWithinAt_hillMap_zero hc.one_le_m₄
/-- Strict negativity of `deriv c.toFeedback.λP` on `(0, ∞)` when `0 < c.λHatP`. -/
theorem «deriv_toFeedback_λP_neg» (hpos : 0 < c.«λHatP») :
    ∀ w ∈ Ioi (0 : ℝ), deriv c.toFeedback.«λP» w < 0 := fun w hw ↦ by
  rw [HillCoeffs.«toFeedback_λP»]
  exact deriv_hillMap_neg hpos hc.k₃_pos (by linarith [hc.one_le_m₃]) hw
/-- Strict negativity of `deriv c.toFeedback.λR` on `(0, ∞)` when `0 < c.λHatR`. -/
theorem «deriv_toFeedback_λR_neg» (hpos : 0 < c.«λHatR») :
    ∀ p ∈ Ioi (0 : ℝ), deriv c.toFeedback.«λR» p < 0 := fun p hp ↦ by
  rw [HillCoeffs.«toFeedback_λR»]
  exact deriv_hillMap_neg hpos hc.k₄_pos (by linarith [hc.one_le_m₄]) hp
end HillFeedbackHelpers

end ReflectionAndHill

/-! ### Section 5.1: Extinction--Growth Threshold at the Origin -/

section OriginThreshold

/-- Open-loop Jacobian `A(Δp)` of the reduced two-compartment ODE system at `(0, 0)`. -/
noncomputable def originJacobian (F : LineageFeedback) (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then F.renewalBias * F.«λP» 0 else F.«λR» 0)
    else (if j = 0 then (1 - F.renewalBias) * F.«λP» 0 else -(δ + F.«λR» 0))

/-- Definitional unfolding of `originJacobian`. -/
theorem originJacobian_def (F : LineageFeedback) (δ : ℝ) : originJacobian F δ =
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then F.renewalBias * F.«λP» 0 else F.«λR» 0)
      else (if j = 0 then (1 - F.renewalBias) * F.«λP» 0 else -(δ + F.«λR» 0)) := rfl
/-- Entry evaluation lemma for `originJacobian`. -/
@[simp, grind =] theorem originJacobian_apply (F : LineageFeedback) (δ : ℝ) (i j : Fin 2) :
    originJacobian F δ i j = if i = 0 then (if j = 0 then F.renewalBias * F.«λP» 0 else F.«λR» 0)
      else (if j = 0 then (1 - F.renewalBias) * F.«λP» 0 else -(δ + F.«λR» 0)) := rfl
/-- Trace formula `tr A(Δp) = Δp * λ_P(0) - (δ + λ_R(0))` for the origin Jacobian. -/
theorem originJacobian_trace (F : LineageFeedback) (δ : ℝ) :
    (originJacobian F δ).trace = F.renewalBias * F.«λP» 0 - (δ + F.«λR» 0) := by
  simp [Matrix.trace_fin_two]; ring
/-- Polynomial determinant formula `det A(Δp) = -λ_P(0) * (δ * Δp + λ_R(0))` for the origin
Jacobian (valid for all `δ : ℝ`). -/
theorem originJacobian_det_eq (F : LineageFeedback) (δ : ℝ) :
    (originJacobian F δ).det = -F.«λP» 0 * (δ * F.renewalBias + F.«λR» 0) := by
  simp [Matrix.det_fin_two]; ring
/-- Guarded determinant formula `det A(Δp) = -δ * λ_P(0) * (Δp + λ_R(0) / δ)` when `δ ≠ 0`. -/
theorem originJacobian_det (F : LineageFeedback) {δ : ℝ} (hδ : δ ≠ 0) :
    (originJacobian F δ).det = -δ * F.«λP» 0 * (F.renewalBias + F.«λR» 0 / δ) := by
  rw [originJacobian_det_eq]; field_simp [hδ]
/-- Critical open-loop renewal-bias threshold `Δp_crit = -λ_R(0) / δ`. -/
noncomputable def dpCrit (F : LineageFeedback) (δ : ℝ) : ℝ := -F.«λR» 0 / δ
/-- Definitional unfolding of `dpCrit`. -/
theorem dpCrit_def (F : LineageFeedback) (δ : ℝ) : dpCrit F δ = -F.«λR» 0 / δ := rfl
/-- Evaluation lemma for `dpCrit`. -/
@[simp, grind =] theorem dpCrit_apply (F : LineageFeedback) (δ : ℝ) :
    dpCrit F δ = -F.«λR» 0 / δ := rfl
/-- Reflection-extended reduced planar vector field on `ℝ × ℝ`, agreeing identically with
`reducedField F δ` on `[0, ∞) × [0, ∞)` and inheriting two-sided derivatives at `(0, 0)`. -/
noncomputable def reducedFieldOriginExt (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((reflNonnegExtend F.p₁ z.2 - reflNonnegExtend F.p₂ z.2) * reflNonnegExtend F.«λP» z.2 * z.1 +
      reflNonnegExtend F.«λR» z.1 * z.2,
    (1 - reflNonnegExtend F.p₁ z.2 + reflNonnegExtend F.p₂ z.2) *
        reflNonnegExtend F.«λP» z.2 * z.1 - (δ + reflNonnegExtend F.«λR» z.1) * z.2)
/-- Definitional unfolding of `reducedFieldOriginExt`. -/
theorem reducedFieldOriginExt_def (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    reducedFieldOriginExt F δ z =
      ((reflNonnegExtend F.p₁ z.2 - reflNonnegExtend F.p₂ z.2) * reflNonnegExtend F.«λP» z.2 * z.1 +
          reflNonnegExtend F.«λR» z.1 * z.2,
        (1 - reflNonnegExtend F.p₁ z.2 + reflNonnegExtend F.p₂ z.2) *
            reflNonnegExtend F.«λP» z.2 * z.1 - (δ + reflNonnegExtend F.«λR» z.1) * z.2) := rfl
/-- Evaluation lemma for `reducedFieldOriginExt`. -/
@[simp, grind =] theorem reducedFieldOriginExt_apply (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    reducedFieldOriginExt F δ z =
      ((reflNonnegExtend F.p₁ z.2 - reflNonnegExtend F.p₂ z.2) * reflNonnegExtend F.«λP» z.2 * z.1 +
          reflNonnegExtend F.«λR» z.1 * z.2,
        (1 - reflNonnegExtend F.p₁ z.2 + reflNonnegExtend F.p₂ z.2) *
            reflNonnegExtend F.«λP» z.2 * z.1 - (δ + reflNonnegExtend F.«λR» z.1) * z.2) := rfl
/-- The origin `(0, 0)` is an equilibrium of `reducedFieldOriginExt F δ`. -/
theorem reducedFieldOriginExt_zero (F : LineageFeedback) (δ : ℝ) :
    reducedFieldOriginExt F δ (0, 0) = 0 := by simp [reducedFieldOriginExt_apply]
/-- Agreement of `reducedFieldOriginExt F δ` with `reducedField F δ` on `[0, ∞) × [0, ∞)`. -/
theorem reducedFieldOriginExt_eq_reducedField (F : LineageFeedback) (δ : ℝ) {z : ℝ × ℝ}
    (hz₁ : 0 ≤ z.1) (hz₂ : 0 ≤ z.2) : reducedFieldOriginExt F δ z = reducedField F δ z := by
  rw [reducedFieldOriginExt_apply, reducedField_apply, reflNonnegExtend_of_nonneg F.p₁ hz₂,
    reflNonnegExtend_of_nonneg F.p₂ hz₂, reflNonnegExtend_of_nonneg F.«λP» hz₂,
    reflNonnegExtend_of_nonneg F.«λR» hz₁]
/-- Fréchet derivative of `reducedFieldOriginExt F δ` at `(0, 0)` equals
`ODE.prodMatrixCLM (originJacobian F δ)` whenever `F.p₁, F.p₂, F.λP, F.λR` have right-hand
derivatives at `0` on `[0, ∞)`. -/
theorem hasFDerivAt_reducedFieldOriginExt_zero (F : LineageFeedback) (δ : ℝ)
    {p₁' p₂' lamP' lamR' : ℝ}
    (hp₁ : HasDerivWithinAt F.p₁ p₁' (Ici 0) 0) (hp₂ : HasDerivWithinAt F.p₂ p₂' (Ici 0) 0)
    (hlamP : HasDerivWithinAt F.«λP» lamP' (Ici 0) 0)
    (hlamR : HasDerivWithinAt F.«λR» lamR' (Ici 0) 0) :
    HasFDerivAt (reducedFieldOriginExt F δ) (ODE.prodMatrixCLM (originJacobian F δ)) (0, 0) := by
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
  have hp₁_z := (hasDerivAt_reflNonnegExtend_zero hp₁).comp_hasFDerivAt (0, 0) hsnd
  have hp₂_z := (hasDerivAt_reflNonnegExtend_zero hp₂).comp_hasFDerivAt (0, 0) hsnd
  have hlamP_z := (hasDerivAt_reflNonnegExtend_zero hlamP).comp_hasFDerivAt (0, 0) hsnd
  have hlamR_z := (hasDerivAt_reflNonnegExtend_zero hlamR).comp_hasFDerivAt (0, 0) hfst
  have hd₁ := (((hp₁_z.sub hp₂_z).mul hlamP_z).mul hfst).add (hlamR_z.mul hsnd)
  have hd₂ := ((((hasFDerivAt_const (1 : ℝ) (0, 0)).sub hp₁_z).add hp₂_z).mul hlamP_z |>.mul
    hfst).sub (((hasFDerivAt_const δ (0, 0)).add hlamR_z).mul hsnd)
  refine (hd₁.prodMk hd₂).congr_fderiv ?_; apply ContinuousLinearMap.ext; intro p; ext
  · simp [ODE.prodMatrixCLM_apply, originJacobian_apply, LineageFeedback.renewalBias_def]
  · simp [ODE.prodMatrixCLM_apply, originJacobian_apply, LineageFeedback.renewalBias_def]; ring
/-- Global `C^1` regularity of `reducedFieldOriginExt F δ` on `ℝ × ℝ` when `F.p₁, F.p₂, F.λP, F.λR`
are `C^1` on `(0, ∞)` with right-continuous derivatives at `0`. -/
theorem contDiff_reducedFieldOriginExt (F : LineageFeedback) (δ : ℝ) {p₁' p₂' lamP' lamR' : ℝ}
    (hp₁_c1 : ContDiffOn ℝ 1 F.p₁ (Ioi 0)) (hp₁_zero : HasDerivWithinAt F.p₁ p₁' (Ici 0) 0)
    (hp₁_lim : Tendsto (deriv F.p₁) (𝓝[>] 0) (𝓝 p₁'))
    (hp₂_c1 : ContDiffOn ℝ 1 F.p₂ (Ioi 0)) (hp₂_zero : HasDerivWithinAt F.p₂ p₂' (Ici 0) 0)
    (hp₂_lim : Tendsto (deriv F.p₂) (𝓝[>] 0) (𝓝 p₂'))
    (hlamP_c1 : ContDiffOn ℝ 1 F.«λP» (Ioi 0))
    (hlamP_zero : HasDerivWithinAt F.«λP» lamP' (Ici 0) 0)
    (hlamP_lim : Tendsto (deriv F.«λP») (𝓝[>] 0) (𝓝 lamP'))
    (hlamR_c1 : ContDiffOn ℝ 1 F.«λR» (Ioi 0))
    (hlamR_zero : HasDerivWithinAt F.«λR» lamR' (Ici 0) 0)
    (hlamR_lim : Tendsto (deriv F.«λR») (𝓝[>] 0) (𝓝 lamR')) :
    ContDiff ℝ 1 (reducedFieldOriginExt F δ) := by
  have hfst : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.1) := contDiff_fst
  have hsnd : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.2) := contDiff_snd
  have hp₁_e := (contDiff_reflNonnegExtend hp₁_c1 hp₁_zero hp₁_lim).comp hsnd
  have hp₂_e := (contDiff_reflNonnegExtend hp₂_c1 hp₂_zero hp₂_lim).comp hsnd
  have hlamP_e := (contDiff_reflNonnegExtend hlamP_c1 hlamP_zero hlamP_lim).comp hsnd
  have hlamR_e := (contDiff_reflNonnegExtend hlamR_c1 hlamR_zero hlamR_lim).comp hfst
  have hc₁ := (((hp₁_e.sub hp₂_e).mul hlamP_e).mul hfst).add (hlamR_e.mul hsnd)
  have hc₂ := ((((contDiff_const (c := (1 : ℝ)).sub hp₁_e).add hp₂_e).mul hlamP_e).mul hfst).sub
    ((contDiff_const (c := δ).add hlamR_e).mul hsnd)
  exact contDiffOn_univ.mp ((hc₁.prodMk hc₂).contDiffOn.congr fun x _ ↦ by simp)
/-- Local `C^1` regularity of `reducedFieldOriginExt F δ` at `(0, 0)`. -/
theorem contDiffAt_reducedFieldOriginExt_zero (F : LineageFeedback) (δ : ℝ)
    {p₁' p₂' lamP' lamR' : ℝ}
    (hp₁_c1 : ContDiffOn ℝ 1 F.p₁ (Ioi 0)) (hp₁_zero : HasDerivWithinAt F.p₁ p₁' (Ici 0) 0)
    (hp₁_lim : Tendsto (deriv F.p₁) (𝓝[>] 0) (𝓝 p₁'))
    (hp₂_c1 : ContDiffOn ℝ 1 F.p₂ (Ioi 0)) (hp₂_zero : HasDerivWithinAt F.p₂ p₂' (Ici 0) 0)
    (hp₂_lim : Tendsto (deriv F.p₂) (𝓝[>] 0) (𝓝 p₂'))
    (hlamP_c1 : ContDiffOn ℝ 1 F.«λP» (Ioi 0))
    (hlamP_zero : HasDerivWithinAt F.«λP» lamP' (Ici 0) 0)
    (hlamP_lim : Tendsto (deriv F.«λP») (𝓝[>] 0) (𝓝 lamP'))
    (hlamR_c1 : ContDiffOn ℝ 1 F.«λR» (Ioi 0))
    (hlamR_zero : HasDerivWithinAt F.«λR» lamR' (Ici 0) 0)
    (hlamR_lim : Tendsto (deriv F.«λR») (𝓝[>] 0) (𝓝 lamR')) :
    ContDiffAt ℝ 1 (reducedFieldOriginExt F δ) (0, 0) :=
  (contDiff_reducedFieldOriginExt F δ hp₁_c1 hp₁_zero hp₁_lim hp₂_c1 hp₂_zero hp₂_lim
    hlamP_c1 hlamP_zero hlamP_lim hlamR_c1 hlamR_zero hlamR_lim).contDiffAt
/-- Every admissible Hill coefficient set gives `HasFDerivAt` for `reducedFieldOriginExt` at
`(0, 0)`. -/
theorem hasFDerivAt_reducedFieldOriginExt_hill_zero (c : HillCoeffs) [IsAdmissibleHill c]
    (δ : ℝ) : HasFDerivAt (reducedFieldOriginExt c.toFeedback δ)
      (ODE.prodMatrixCLM (originJacobian c.toFeedback δ)) (0, 0) :=
  hasFDerivAt_reducedFieldOriginExt_zero c.toFeedback δ
    (hasDerivWithinAt_toFeedback_p₁_zero c) (hasDerivWithinAt_toFeedback_p₂_zero c)
    («hasDerivWithinAt_toFeedback_λP_zero» c) («hasDerivWithinAt_toFeedback_λR_zero» c)
/-- Every admissible Hill coefficient set gives `ContDiffAt ℝ 1` for `reducedFieldOriginExt` at
`(0, 0)`. -/
theorem contDiffAt_reducedFieldOriginExt_hill_zero (c : HillCoeffs) [hc : IsAdmissibleHill c]
    (δ : ℝ) : ContDiffAt ℝ 1 (reducedFieldOriginExt c.toFeedback δ) (0, 0) :=
  contDiffAt_reducedFieldOriginExt_zero c.toFeedback δ
    (contDiffOn_Ioi_toFeedback_p₁ c) (hasDerivWithinAt_toFeedback_p₁_zero c)
    (by rw [HillCoeffs.toFeedback_p₁]; exact tendsto_deriv_hillMap_zero hc.k₁_pos hc.one_le_m₁)
    (contDiffOn_Ioi_toFeedback_p₂ c) (hasDerivWithinAt_toFeedback_p₂_zero c)
    (by rw [HillCoeffs.toFeedback_p₂]; exact tendsto_deriv_hillMap_zero hc.k₂_pos hc.one_le_m₂)
    («contDiffOn_Ioi_toFeedback_λP» c) («hasDerivWithinAt_toFeedback_λP_zero» c)
    (by rw [HillCoeffs.«toFeedback_λP»]; exact tendsto_deriv_hillMap_zero hc.k₃_pos hc.one_le_m₃)
    («contDiffOn_Ioi_toFeedback_λR» c) («hasDerivWithinAt_toFeedback_λR_zero» c)
    (by rw [HillCoeffs.«toFeedback_λR»]; exact tendsto_deriv_hillMap_zero hc.k₄_pos hc.one_le_m₄)
/-- **Extinction regime (`thm:extinction_growth` (i))**: when `0 < δ`, `0 < λ_P(0)`, `0 ≤ λ_R(0)`,
`Δp < Δp_crit`, and all four feedback maps are right-differentiable at `0` on `[0, ∞)`, the origin
Jacobian has negative trace and positive determinant, and `(0, 0)` is locally asymptotically
stable for `reducedFieldOriginExt F δ`. -/
theorem origin_extinction_regime {F : LineageFeedback} {δ p₁' p₂' lamP' lamR' : ℝ}
    (hδ : 0 < δ) (hlamP : 0 < F.«λP» 0) (hlamR : 0 ≤ F.«λR» 0)
    (hcrit : F.renewalBias < dpCrit F δ) (hp₁ : HasDerivWithinAt F.p₁ p₁' (Ici 0) 0)
    (hp₂ : HasDerivWithinAt F.p₂ p₂' (Ici 0) 0) (hlamP_d : HasDerivWithinAt F.«λP» lamP' (Ici 0) 0)
    (hlamR_d : HasDerivWithinAt F.«λR» lamR' (Ici 0) 0) :
    (originJacobian F δ).trace < 0 ∧ 0 < (originJacobian F δ).det ∧
    ODE.IsLocallyAsymptoticallyStable (reducedFieldOriginExt F δ) (0, 0) := by
  have hneg_crit : F.renewalBias < 0 := by
    rw [dpCrit_apply] at hcrit
    have : -F.«λR» 0 / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlamR) hδ.le
    linarith
  have htr : (originJacobian F δ).trace < 0 := by
    rw [originJacobian_trace]; have := mul_neg_of_neg_of_pos hneg_crit hlamP; linarith
  have hdet : 0 < (originJacobian F δ).det := by
    rw [originJacobian_det F hδ.ne', dpCrit_apply] at *
    have hsum : F.renewalBias + F.«λR» 0 / δ < 0 := by rw [neg_div] at hcrit; linarith
    exact mul_pos_of_neg_of_neg (by nlinarith) hsum
  exact ⟨htr, hdet, ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (reducedFieldOriginExt_zero F δ)
    (hasFDerivAt_reducedFieldOriginExt_zero F δ hp₁ hp₂ hlamP_d hlamR_d) htr hdet⟩
/-- **Threshold regime (`thm:extinction_growth` (ii))**: when `δ ≠ 0` and `Δp = Δp_crit`, the
origin Jacobian has zero determinant and admits `0` as an explicit characteristic root. -/
theorem origin_threshold_regime {F : LineageFeedback} {δ : ℝ}
    (hδ : δ ≠ 0) (hcrit : F.renewalBias = dpCrit F δ) : (originJacobian F δ).det = 0 ∧
    ((originJacobian F δ).map Complex.ofReal).charpoly.eval 0 = 0 := by
  have hdet : (originJacobian F δ).det = 0 := by
    rw [originJacobian_det F hδ, hcrit, dpCrit_apply]; simp [neg_div]
  refine ⟨hdet, ?_⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff, ← Matrix.det_fin_two]
  simp [hdet]

/-- **Growth regime (`thm:extinction_growth` (iii))**: when `0 < δ`, `0 < λ_P(0)`, `Δp_crit < Δp`,
and the feedback maps are `C^1` on `(0, ∞)` with right-continuous derivatives at `0`, the origin
Jacobian has strictly negative determinant, a strictly positive real eigenvalue, fails Lyapunov
stability, and admits full hyperbolic saddle local stable and unstable manifold graphs with
non-equilibrium converging forward and backward integral curves. -/
theorem origin_growth_regime {F : LineageFeedback} {δ p₁' p₂' lamP' lamR' : ℝ}
    (hδ : 0 < δ) (hlamP : 0 < F.«λP» 0) (hcrit : dpCrit F δ < F.renewalBias)
    (hp₁_c1 : ContDiffOn ℝ 1 F.p₁ (Ioi 0)) (hp₁_zero : HasDerivWithinAt F.p₁ p₁' (Ici 0) 0)
    (hp₁_lim : Tendsto (deriv F.p₁) (𝓝[>] 0) (𝓝 p₁'))
    (hp₂_c1 : ContDiffOn ℝ 1 F.p₂ (Ioi 0)) (hp₂_zero : HasDerivWithinAt F.p₂ p₂' (Ici 0) 0)
    (hp₂_lim : Tendsto (deriv F.p₂) (𝓝[>] 0) (𝓝 p₂'))
    (hlamP_c1 : ContDiffOn ℝ 1 F.«λP» (Ioi 0))
    (hlamP_zero : HasDerivWithinAt F.«λP» lamP' (Ici 0) 0)
    (hlamP_lim : Tendsto (deriv F.«λP») (𝓝[>] 0) (𝓝 lamP'))
    (hlamR_c1 : ContDiffOn ℝ 1 F.«λR» (Ioi 0))
    (hlamR_zero : HasDerivWithinAt F.«λR» lamR' (Ici 0) 0)
    (hlamR_lim : Tendsto (deriv F.«λR») (𝓝[>] 0) (𝓝 lamR')) :
    let V := reducedFieldOriginExt F δ; let A := ODE.prodMatrixCLM (originJacobian F δ)
    (originJacobian F δ).det < 0 ∧
    (∃ μ : ℝ, 0 < μ ∧ ((originJacobian F δ).map Complex.ofReal).charpoly.eval (μ : ℂ) = 0) ∧
    ¬ ODE.IsLyapunovStable V (0, 0) ∧
    (∃ P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), IsIdempotentElem P ∧ Commute A P ∧
      P ≠ 0 ∧ ContinuousLinearMap.id ℝ (ℝ × ℝ) - P ≠ 0 ∧
      (∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : ℝ × ℝ,
          ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ v : ℝ × ℝ,
          ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ 1 g z) ∧
        (∀ z, P (g z) = 0) ∧ (∀ z, g (P z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V ((0, 0) + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
          (fun z ↦ z + g z) '' (range P ∩ closedBall 0 ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V w) (Ici 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ 1 g z) ∧
        (∀ z, (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) (g z) = 0) ∧
        (∀ z, g ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V ((0, 0) + w)) (Iic 0) ∧
          y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r)) ∧ ‖z - P z‖ ≤ ρ} =
          (fun z ↦ z + g z) ''
            (range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) ∩ closedBall 0 ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ V w) (Iic 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0)))) := by
  have hdet : (originJacobian F δ).det < 0 := by
    rw [originJacobian_det F hδ.ne', dpCrit_apply] at *
    have hsum : 0 < F.renewalBias + F.«λR» 0 / δ := by rw [neg_div] at hcrit; linarith
    exact mul_neg_of_neg_of_pos (by nlinarith) hsum
  have heig : ∃ μ : ℝ, 0 < μ ∧
      ((originJacobian F δ).map Complex.ofReal).charpoly.eval (μ : ℂ) = 0 := by
    have hdet_entries : (originJacobian F δ) 0 0 * (originJacobian F δ) 1 1 -
        (originJacobian F δ) 0 1 * (originJacobian F δ) 1 0 < 0 := by rwa [← Matrix.det_fin_two]
    obtain ⟨μ, hμ_pos, hμ_root⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet_entries
    exact ⟨μ, hμ_pos, (ODE.isPlanarCharRoot_iff_charpoly (originJacobian F δ) μ).mpr hμ_root⟩
  have hf_c1 := contDiffAt_reducedFieldOriginExt_zero F δ hp₁_c1 hp₁_zero hp₁_lim
    hp₂_c1 hp₂_zero hp₂_lim hlamP_c1 hlamP_zero hlamP_lim hlamR_c1 hlamR_zero hlamR_lim
  have hf_fderiv := hasFDerivAt_reducedFieldOriginExt_zero F δ hp₁_zero hp₂_zero hlamP_zero
    hlamR_zero
  have hdet_clm : (ODE.prodMatrixCLM (originJacobian F δ) (1, 0)).1 *
      (ODE.prodMatrixCLM (originJacobian F δ) (0, 1)).2 -
      (ODE.prodMatrixCLM (originJacobian F δ) (0, 1)).1 *
      (ODE.prodMatrixCLM (originJacobian F δ) (1, 0)).2 < 0 := by
    simpa [ODE.prodMatrixCLM_apply, Matrix.det_fin_two] using hdet
  exact ⟨hdet, heig, ODE.not_isLyapunovStable_of_contDiffAt_det_neg
      (reducedFieldOriginExt_zero F δ) hf_c1 hf_fderiv hdet,
    ODE.exists_planar_saddle_localManifolds_of_det_neg (n := 1) le_rfl hf_c1
      (reducedFieldOriginExt_zero F δ) hf_fderiv hdet_clm⟩

/-- Extinction-regime instantiation for any admissible `HillCoeffs` with `Δp < Δp_crit`. -/
theorem origin_extinction_regime_hill (c : HillCoeffs) [hc : IsAdmissibleHill c] {δ : ℝ}
    (hδ : 0 < δ) (hlamP : 0 < c.«λHatP»)
    (hcrit : c.toFeedback.renewalBias < dpCrit c.toFeedback δ) :
    (originJacobian c.toFeedback δ).trace < 0 ∧ 0 < (originJacobian c.toFeedback δ).det ∧
    ODE.IsLocallyAsymptoticallyStable (reducedFieldOriginExt c.toFeedback δ) (0, 0) :=
  origin_extinction_regime hδ (by rwa [HillCoeffs.«toFeedback_λP_zero»])
    (by rw [HillCoeffs.«toFeedback_λR_zero»]; exact hc.«λHatR_nonneg»)
    hcrit (hasDerivWithinAt_toFeedback_p₁_zero c) (hasDerivWithinAt_toFeedback_p₂_zero c)
    («hasDerivWithinAt_toFeedback_λP_zero» c) («hasDerivWithinAt_toFeedback_λR_zero» c)

/-- Growth-regime instantiation for any admissible `HillCoeffs` with `Δp_crit < Δp`. -/
theorem origin_growth_regime_hill (c : HillCoeffs) [hc : IsAdmissibleHill c] {δ : ℝ}
    (hδ : 0 < δ) (hlamP : 0 < c.«λHatP»)
    (hcrit : dpCrit c.toFeedback δ < c.toFeedback.renewalBias) :
    (originJacobian c.toFeedback δ).det < 0 ∧
    (∃ μ : ℝ, 0 < μ ∧
      ((originJacobian c.toFeedback δ).map Complex.ofReal).charpoly.eval (μ : ℂ) = 0) ∧
    ¬ ODE.IsLyapunovStable (reducedFieldOriginExt c.toFeedback δ) (0, 0) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedFieldOriginExt c.toFeedback δ w)
        (Ici 0) ∧ y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedFieldOriginExt c.toFeedback δ w)
        (Iic 0) ∧ y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) := by
  obtain ⟨hdet, heig, hns, _, _, _, _, _, _, _, hfwd, _, hbwd⟩ :=
    origin_growth_regime hδ (by rwa [HillCoeffs.«toFeedback_λP_zero»]) hcrit
      (contDiffOn_Ioi_toFeedback_p₁ c) (hasDerivWithinAt_toFeedback_p₁_zero c)
      (by rw [HillCoeffs.toFeedback_p₁]; exact tendsto_deriv_hillMap_zero hc.k₁_pos hc.one_le_m₁)
      (contDiffOn_Ioi_toFeedback_p₂ c) (hasDerivWithinAt_toFeedback_p₂_zero c)
      (by rw [HillCoeffs.toFeedback_p₂]; exact tendsto_deriv_hillMap_zero hc.k₂_pos hc.one_le_m₂)
      («contDiffOn_Ioi_toFeedback_λP» c) («hasDerivWithinAt_toFeedback_λP_zero» c)
      (by rw [HillCoeffs.«toFeedback_λP»]; exact tendsto_deriv_hillMap_zero hc.k₃_pos hc.one_le_m₃)
      («contDiffOn_Ioi_toFeedback_λR» c) («hasDerivWithinAt_toFeedback_λR_zero» c)
      (by rw [HillCoeffs.«toFeedback_λR»]; exact tendsto_deriv_hillMap_zero hc.k₄_pos hc.one_le_m₄)
  exact ⟨hdet, heig, hns, hfwd, hbwd⟩

/-! #### Origin-Threshold Concrete Witnesses (`HillCoeffs`) -/

/-- Explicit extinction-regime Hill coefficients: `p̂₁ = 1/10`, `p̂₂ = 4/5`, `λ̂_P = 1`,
`λ̂_R = 1/5`, `kᵢ = 1`, `mᵢ = 2`. Under `δ = 1/2`, `Δp = -7/10 < -2/5 = Δp_crit`. -/
noncomputable def extinctionHillCoeffs : HillCoeffs :=
  ⟨1 / 10, 4 / 5, 1, 1 / 5, 1, 1, 1, 1, 2, 2, 2, 2⟩
/-- Admissibility proof for `extinctionHillCoeffs`. -/
instance instIsAdmissibleHillExtinctionHillCoeffs : IsAdmissibleHill extinctionHillCoeffs :=
  ⟨by change (0 : ℝ) ≤ 1 / 10; norm_num, by change (0 : ℝ) ≤ 4 / 5; norm_num,
   by change (1 / 10 + 4 / 5 : ℝ) ≤ 1; norm_num,
   by change (0 : ℝ) ≤ 1; norm_num, by change (0 : ℝ) ≤ 1 / 5; norm_num,
   by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num,
   by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num,
   by change (1 : ℝ) ≤ 2; norm_num, by change (1 : ℝ) ≤ 2; norm_num,
   by change (1 : ℝ) ≤ 2; norm_num, by change (1 : ℝ) ≤ 2; norm_num⟩
/-- Explicit threshold-regime Hill coefficients: `p̂₁ = 1/5`, `p̂₂ = 3/5`, `λ̂_P = 1`, `λ̂_R = 1/5`,
`kᵢ = 1`, `mᵢ = 2`. Under `δ = 1/2`, `Δp = -2/5 = Δp_crit`. -/
noncomputable def thresholdHillCoeffs : HillCoeffs :=
  ⟨1 / 5, 3 / 5, 1, 1 / 5, 1, 1, 1, 1, 2, 2, 2, 2⟩
/-- Admissibility proof for `thresholdHillCoeffs`. -/
instance instIsAdmissibleHillThresholdHillCoeffs : IsAdmissibleHill thresholdHillCoeffs :=
  ⟨by change (0 : ℝ) ≤ 1 / 5; norm_num, by change (0 : ℝ) ≤ 3 / 5; norm_num,
   by change (1 / 5 + 3 / 5 : ℝ) ≤ 1; norm_num,
   by change (0 : ℝ) ≤ 1; norm_num, by change (0 : ℝ) ≤ 1 / 5; norm_num,
   by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num,
   by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num,
   by change (1 : ℝ) ≤ 2; norm_num, by change (1 : ℝ) ≤ 2; norm_num,
   by change (1 : ℝ) ≤ 2; norm_num, by change (1 : ℝ) ≤ 2; norm_num⟩
private lemma refDelta_eq : refDelta = 1 / 2 := rfl
private lemma refHillCoeffs_lamP_eq : refHillCoeffs.«λHatP» = 1 := rfl
private lemma refHillCoeffs_lamR_eq : refHillCoeffs.«λHatR» = 3 / 10 := rfl
private lemma cryptDelta_eq : cryptDelta = 1 / 4 := rfl
private lemma cryptHillCoeffs_lamP_eq : cryptHillCoeffs.«λHatP» = 5884502 / 1000000 := rfl
private lemma cryptHillCoeffs_lamR_eq : cryptHillCoeffs.«λHatR» = 39233 / 1000000 := rfl
/-- Witness: `extinctionHillCoeffs` at `δ = 1/2` lies strictly in the extinction regime
(`Δp < Δp_crit`), so `(0, 0)` is locally asymptotically stable. -/
theorem extinctionHillCoeffs_origin_extinction_regime :
    (originJacobian extinctionHillCoeffs.toFeedback (1 / 2)).trace < 0 ∧
    0 < (originJacobian extinctionHillCoeffs.toFeedback (1 / 2)).det ∧
    ODE.IsLocallyAsymptoticallyStable
      (reducedFieldOriginExt extinctionHillCoeffs.toFeedback (1 / 2)) (0, 0) := by
  refine origin_extinction_regime_hill extinctionHillCoeffs (by norm_num)
    (by change (0 : ℝ) < 1; norm_num) ?_
  rw [HillCoeffs.toFeedback_renewalBias, dpCrit_apply, HillCoeffs.«toFeedback_λR_zero»]
  change 1 / 10 - 4 / 5 < -(1 / 5) / (1 / 2); norm_num
/-- Witness: `thresholdHillCoeffs` at `δ = 1/2` lies exactly on the threshold `Δp = Δp_crit`,
so `det A = 0` and `0` is an eigenvalue. -/
theorem thresholdHillCoeffs_origin_threshold_regime :
    (originJacobian thresholdHillCoeffs.toFeedback (1 / 2)).det = 0 ∧
    ((originJacobian thresholdHillCoeffs.toFeedback (1 / 2)).map Complex.ofReal).charpoly.eval 0 =
      0 := by
  refine origin_threshold_regime (by norm_num) ?_
  rw [HillCoeffs.toFeedback_renewalBias, dpCrit_apply, HillCoeffs.«toFeedback_λR_zero»]
  change 1 / 5 - 3 / 5 = -(1 / 5) / (1 / 2); norm_num
/-- Witness: `(refHillCoeffs, refDelta)` lies in the growth regime (`Δp_crit = -3/5 < -1/5 = Δp`),
so `(0, 0)` is a hyperbolic saddle with converging stable and unstable manifolds. -/
theorem refHillCoeffs_origin_growth_regime :
    (originJacobian refHillCoeffs.toFeedback refDelta).det < 0 ∧
    (∃ μ : ℝ, 0 < μ ∧ ((originJacobian refHillCoeffs.toFeedback refDelta).map
        Complex.ofReal).charpoly.eval (μ : ℂ) = 0) ∧
    ¬ ODE.IsLyapunovStable (reducedFieldOriginExt refHillCoeffs.toFeedback refDelta) (0, 0) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedFieldOriginExt
        refHillCoeffs.toFeedback refDelta w) (Ici 0) ∧ y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedFieldOriginExt
        refHillCoeffs.toFeedback refDelta w) (Iic 0) ∧
      y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) := by
  refine origin_growth_regime_hill refHillCoeffs refDelta_pos
    (by rw [refHillCoeffs_lamP_eq]; norm_num) ?_
  rw [refHillCoeffs_renewalBias, dpCrit_apply, HillCoeffs.«toFeedback_λR_zero»,
    refHillCoeffs_lamR_eq, refDelta_eq]; norm_num
/-- Witness: `(cryptHillCoeffs, cryptDelta)` lies in the growth regime
(`Δp_crit = -0.156932 < -0.146049 = Δp`), so `(0, 0)` is a hyperbolic saddle with converging
stable and unstable manifolds. -/
theorem cryptHillCoeffs_origin_growth_regime :
    (originJacobian cryptHillCoeffs.toFeedback cryptDelta).det < 0 ∧
    (∃ μ : ℝ, 0 < μ ∧ ((originJacobian cryptHillCoeffs.toFeedback cryptDelta).map
        Complex.ofReal).charpoly.eval (μ : ℂ) = 0) ∧
    ¬ ODE.IsLyapunovStable (reducedFieldOriginExt cryptHillCoeffs.toFeedback cryptDelta) (0, 0) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedFieldOriginExt
        cryptHillCoeffs.toFeedback cryptDelta w) (Ici 0) ∧
      y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
    (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ reducedFieldOriginExt
        cryptHillCoeffs.toFeedback cryptDelta w) (Iic 0) ∧
      y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) := by
  refine origin_growth_regime_hill cryptHillCoeffs cryptDelta_pos
    (by rw [cryptHillCoeffs_lamP_eq]; norm_num) ?_
  rw [cryptHillCoeffs_renewalBias, dpCrit_apply, HillCoeffs.«toFeedback_λR_zero»,
    cryptHillCoeffs_lamR_eq, cryptDelta_eq]; norm_num

end OriginThreshold

end Papers.arxiv_2603_12713
end
