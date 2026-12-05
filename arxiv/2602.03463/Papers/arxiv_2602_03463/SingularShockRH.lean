module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Gargyants, Anna Konovalova, Olga
   Rozanova, "Internal free boundary problem for cold plasma equations", arXiv:2602.03463 (v1),
   https://arxiv.org/abs/2602.03463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03463.SingularShockDefs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Generalized Rankine–Hugoniot Conditions for Singular Shocks

This module formalizes Theorem 1 (`\eqref{RH1}`, `\eqref{RH2}`) from Section 3.1 of Lidia
Gargyants, Anna Konovalova, and Olga Rozanova, *Internal free boundary problem for cold plasma
equations* (`arXiv:2602.03463v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_03463.generalizedRH_conservationLaw`: general scalar singular-shock
  Rankine–Hugoniot jump law `a'(t) = -[f]|_{x = Φ(t)} + [u]|_{x = Φ(t)} Φ'(t)` derived directly
  from the moving-interface weak form against smooth compactly supported test functions
  `φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ)`, recovering the bulk conservation laws `∂_t u_± + ∂_x f_± = 0`
  on `{x < Φ(t)}` and `{x > Φ(t)}` internally.
* `Papers.arxiv_2602_03463.interiorConservativePDEs_of_isGeneralizedSingularSol`: recovery of the
  pointwise conservative mass and total energy equations on `{x < Φ(t)}` and `{x > Φ(t)}` for
  `t > 0` from `IsGeneralizedSingularSol` and `IsPiecewiseC1Sides`.
* `Papers.arxiv_2602_03463.generalizedRankineHugoniot_of_isGeneralizedSingularSol`: Theorem 1
  (`\eqref{RH1}`, `\eqref{RH2}`), deriving the coupled ODEs for the singular mass amplitude `e(t)`
  and singular kinetic energy `e(t) (Φ'(t))^2 / 2` along `x = Φ(t)` from `IsGeneralizedSingularSol`
  and `IsPiecewiseC1Sides`.

## Source correspondence

* `Riemann_Lida31_12.tex` (`arXiv:2602.03463v1`):
  * Section 3.1, Theorem 1, `\eqref{RH1}`, `\eqref{RH2}`:
    `generalizedRH_conservationLaw`, `interiorConservativePDEs_of_isGeneralizedSingularSol`,
    `generalizedRankineHugoniot_of_isGeneralizedSingularSol`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_03463

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions

/-! ### Private Integration, Calculus, and Cutoff Helpers -/

private lemma integral_Iio_eq_intervalIntegral {a b : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hg : ∀ x ≤ a, g x = 0) :
    ∫ x in Set.Iio b, g x = ∫ x in a..b, g x := by
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic,
    intervalIntegral.integral_of_le hab,
    ← Set.inter_eq_right.mpr Set.Ioc_subset_Iic_self,
    ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
  by_cases hxa : a < x
  · simp [Set.mem_Ioc.mpr ⟨hxa, hx⟩]
  · simp [hxa, hg x (not_lt.mp hxa)]

private lemma integral_Ioi_eq_intervalIntegral {a b : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hg : ∀ x ≥ b, g x = 0) :
    ∫ x in Set.Ioi a, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab,
    ← Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
    ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  by_cases hxb : x ≤ b
  · simp [Set.mem_Ioc.mpr ⟨hx, hxb⟩]
  · simp [hxb, hg x (not_le.mp hxb).le]

private noncomputable def bumpCutoff (c rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ℝ → ℝ :=
  ({ rIn := rIn, rOut := rOut, rIn_pos := hrIn, rIn_lt_rOut := hr : ContDiffBump c} : ℝ → ℝ)

private lemma bumpCutoff_contDiff {c rIn rOut : ℝ} (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpCutoff c rIn rOut hrIn hr) :=
  ({ rIn := rIn, rOut := rOut, rIn_pos := hrIn, rIn_lt_rOut := hr : ContDiffBump c}).contDiff

private lemma bumpCutoff_hasCompactSupport {c rIn rOut : ℝ} (hrIn : 0 < rIn) (hr : rIn < rOut) :
    HasCompactSupport (bumpCutoff c rIn rOut hrIn hr) :=
  ({ rIn := rIn, rOut := rOut, rIn_pos := hrIn, rIn_lt_rOut := hr :
      ContDiffBump c}).hasCompactSupport

private lemma bumpCutoff_nonneg {c rIn rOut : ℝ} (hrIn : 0 < rIn) (hr : rIn < rOut) (x : ℝ) :
    0 ≤ bumpCutoff c rIn rOut hrIn hr x :=
  ({ rIn := rIn, rOut := rOut, rIn_pos := hrIn, rIn_lt_rOut := hr : ContDiffBump c}).nonneg

private lemma bumpCutoff_eq_one {c rIn rOut : ℝ} (hrIn : 0 < rIn) (hr : rIn < rOut)
    {x : ℝ} (hx : |x - c| ≤ rIn) :
    bumpCutoff c rIn rOut hrIn hr x = 1 :=
  ({ rIn := rIn, rOut := rOut, rIn_pos := hrIn, rIn_lt_rOut := hr :
      ContDiffBump c}).one_of_mem_closedBall (by simpa [Real.dist_eq] using hx)

private lemma bumpCutoff_eq_zero {c rIn rOut : ℝ} (hrIn : 0 < rIn) (hr : rIn < rOut)
    {x : ℝ} (hx : rOut ≤ |x - c|) :
    bumpCutoff c rIn rOut hrIn hr x = 0 :=
  ({ rIn := rIn, rOut := rOut, rIn_pos := hrIn, rIn_lt_rOut := hr :
      ContDiffBump c}).zero_of_le_dist (by simpa [Real.dist_eq] using hx)

private lemma hasDerivAt_partial_time {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (t x : ℝ) :
    HasDerivAt (fun s ↦ u s x) (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t := by
  have hL : HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) (t, x)) (t, x) :=
    (hu.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  simpa [Function.comp_def] using
    hL.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private lemma hasDerivAt_partial_space {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (t x : ℝ) :
    HasDerivAt (fun y ↦ u t y) (fderiv ℝ (Function.uncurry u) (t, x) (0, 1)) x := by
  have hL : HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) (t, x)) (t, x) :=
    (hu.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  simpa [Function.comp_def] using
    hL.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

private lemma continuous_partial_time {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ u s x) t) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine h1.congr fun p ↦ (hasDerivAt_partial_time hu p.1 p.2).deriv.symm

private lemma continuous_partial_space {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    Continuous (Function.uncurry fun t x ↦ deriv (fun y ↦ u t y) x) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (0, 1)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine h1.congr fun p ↦ (hasDerivAt_partial_space hu p.1 p.2).deriv.symm

private lemma hasDerivAt_partial_time_deriv {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t x : ℝ) :
    HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) t := by
  have hd := hasDerivAt_partial_time hu t x
  simpa [hd.deriv] using hd

private lemma bumpCutoff_contDiff_one {c rIn rOut : ℝ} (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ContDiff ℝ 1 (bumpCutoff c rIn rOut hrIn hr) :=
  (bumpCutoff_contDiff hrIn hr).of_le (mod_cast le_top)

private noncomputable def productTestFunction {χ ψ : ℝ → ℝ}
    (hχc : ContDiff ℝ (⊤ : ℕ∞) χ) (hχs : HasCompactSupport χ)
    (hψc : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψs : HasCompactSupport ψ) :
    𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) :=
  TestFunction.mk (fun p : ℝ × ℝ ↦ χ p.1 * ψ p.2)
    ((hχc.comp contDiff_fst).mul (hψc.comp contDiff_snd))
    (HasCompactSupport.of_support_subset_isCompact (hχs.isCompact.prod hψs.isCompact) fun p hp ↦ by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
      exact ⟨subset_tsupport χ hp.1, subset_tsupport ψ hp.2⟩)
    (Set.subset_univ _)

private noncomputable def bumpProductTestFunction
    (c₁ rIn₁ rOut₁ : ℝ) (hrIn₁ : 0 < rIn₁) (hr₁ : rIn₁ < rOut₁)
    (c₂ rIn₂ rOut₂ : ℝ) (hrIn₂ : 0 < rIn₂) (hr₂ : rIn₂ < rOut₂) :
    𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) :=
  productTestFunction
    (bumpCutoff_contDiff (c := c₁) hrIn₁ hr₁) (bumpCutoff_hasCompactSupport (c := c₁) hrIn₁ hr₁)
    (bumpCutoff_contDiff (c := c₂) hrIn₂ hr₂) (bumpCutoff_hasCompactSupport (c := c₂) hrIn₂ hr₂)

private lemma deriv_product_time {χ ψ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (t x : ℝ) :
    deriv (fun s ↦ (fun p : ℝ × ℝ ↦ χ p.1 * ψ p.2) (s, x)) t = deriv χ t * ψ x :=
  (((hχ.differentiable one_ne_zero).differentiableAt.hasDerivAt).mul_const (ψ x)).deriv

private lemma deriv_product_space {χ ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (t x : ℝ) :
    deriv (fun y ↦ (fun p : ℝ × ℝ ↦ χ p.1 * ψ p.2) (t, y)) x = χ t * deriv ψ x :=
  (((hψ.differentiable one_ne_zero).differentiableAt.hasDerivAt).const_mul (χ t)).deriv

private lemma spatial_flux_ftc {f ψ : ℝ → ℝ} {a b c : ℝ}
    (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 1 ψ) :
    (∫ x in a..b, (deriv f x * c * ψ x + f x * c * deriv ψ x)) =
      f b * c * ψ b - f a * c * ψ a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ ((((hf.differentiable one_ne_zero).differentiableAt.hasDerivAt).mul_const c).mul
      ((hψ.differentiable one_ne_zero).differentiableAt.hasDerivAt)).congr_deriv (by ring))
    (Continuous.intervalIntegrable ?_ _ _)
  exact (((hf.continuous_deriv le_rfl).mul continuous_const |>.mul hψ.continuous).add
    ((hf.continuous.mul continuous_const).mul (hψ.continuous_deriv le_rfl)))

private lemma moving_upper_integral_hasDerivAt {u : ℝ → ℝ → ℝ} {χ ψ Φ : ℝ → ℝ}
    {A B δ t : ℝ} (hδ : 0 < δ)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hχ : ContDiff ℝ 1 χ) (hψ : ContDiff ℝ 1 ψ)
    (hΦ : ContDiff ℝ 1 Φ) (hA : A ∈ Icc A B) (hΦ_nhds : ∀ᶠ s in 𝓝 t, Φ s ∈ Icc A B) :
    HasDerivAt (fun s ↦ ∫ x in A..(Φ s), u s x * χ s * ψ x)
      (u t (Φ t) * χ t * ψ (Φ t) * deriv Φ t +
        ∫ x in A..(Φ t), (deriv (fun τ ↦ u τ x) t * χ t * ψ x + u t x * deriv χ t * ψ x)) t := by
  refine intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (F := fun x s ↦ u s x * χ s * ψ x)
    (Ft := fun x s ↦ deriv (fun τ ↦ u τ x) s * χ s * ψ x + u s x * deriv χ s * ψ x)
    hδ ?_ ?_ ?_ hA hΦ_nhds ((hΦ.differentiable one_ne_zero).differentiableAt.hasDerivAt)
  · exact (((hu.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
      (hχ.continuous.comp continuous_snd)).mul (hψ.continuous.comp continuous_fst)).continuousOn
  · exact ((((continuous_partial_time hu).comp (continuous_snd.prodMk continuous_fst)).mul
        (hχ.continuous.comp continuous_snd) |>.mul (hψ.continuous.comp continuous_fst)).add
      (((hu.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
        ((hχ.continuous_deriv le_rfl).comp continuous_snd)).mul
          (hψ.continuous.comp continuous_fst))).continuousOn
  · intro x _ s _
    have hd : HasDerivAt (fun τ ↦ u τ x * χ τ)
        (deriv (fun τ ↦ u τ x) s * χ s + u s x * deriv χ s) s :=
      (hasDerivAt_partial_time_deriv hu s x).mul
        ((hχ.differentiable one_ne_zero).differentiableAt.hasDerivAt)
    convert hd.mul_const (ψ x) using 1
    ring

private lemma moving_lower_integral_hasDerivAt {u : ℝ → ℝ → ℝ} {χ ψ Φ : ℝ → ℝ}
    {A B δ t : ℝ} (hδ : 0 < δ)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hχ : ContDiff ℝ 1 χ) (hψ : ContDiff ℝ 1 ψ)
    (hΦ : ContDiff ℝ 1 Φ) (hB : B ∈ Icc A B) (hΦ_nhds : ∀ᶠ s in 𝓝 t, Φ s ∈ Icc A B) :
    HasDerivAt (fun s ↦ ∫ x in (Φ s)..B, u s x * χ s * ψ x)
      (-u t (Φ t) * χ t * ψ (Φ t) * deriv Φ t +
        ∫ x in (Φ t)..B, (deriv (fun τ ↦ u τ x) t * χ t * ψ x + u t x * deriv χ t * ψ x)) t := by
  have hleib := intervalIntegral.hasDerivAt_integral_lower_of_continuousOn
    (F := fun x s ↦ u s x * χ s * ψ x)
    (Ft := fun x s ↦ deriv (fun τ ↦ u τ x) s * χ s * ψ x + u s x * deriv χ s * ψ x)
    hδ
    (((hu.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
      (hχ.continuous.comp continuous_snd)).mul (hψ.continuous.comp continuous_fst)).continuousOn
    ((((continuous_partial_time hu).comp (continuous_snd.prodMk continuous_fst)).mul
        (hχ.continuous.comp continuous_snd) |>.mul (hψ.continuous.comp continuous_fst)).add
      (((hu.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
        ((hχ.continuous_deriv le_rfl).comp continuous_snd)).mul
          (hψ.continuous.comp continuous_fst))).continuousOn
    (fun x _ s _ ↦ by
      have hd : HasDerivAt (fun τ ↦ u τ x * χ τ)
          (deriv (fun τ ↦ u τ x) s * χ s + u s x * deriv χ s) s :=
        (hasDerivAt_partial_time_deriv hu s x).mul
          ((hχ.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      convert hd.mul_const (ψ x) using 1
      ring)
    hB hΦ_nhds ((hΦ.differentiable one_ne_zero).differentiableAt.hasDerivAt)
  exact hleib.congr_deriv (by ring)

private lemma deriv_eq_zero_of_Iic {f : ℝ → ℝ} {a x : ℝ}
    (hf : ContDiff ℝ 1 f) (h0 : ∀ y ≤ a, f y = 0) (hx : x ≤ a) : deriv f x = 0 := by
  have hlt : ∀ y < a, deriv f y = 0 := by
    intro y hy
    have hev : f =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      exact h0 z hz.le
    simpa using hev.deriv_eq
  rcases lt_or_eq_of_le hx with h | rfl
  · exact hlt x h
  · have ht1 : Tendsto (deriv f) (𝓝[<] x) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hlt y hy).symm)
    have ht2 : Tendsto (deriv f) (𝓝[<] x) (𝓝 (deriv f x)) :=
      (hf.continuous_deriv le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht2 ht1

private lemma deriv_eq_zero_of_Ici {f : ℝ → ℝ} {a x : ℝ}
    (hf : ContDiff ℝ 1 f) (h0 : ∀ y ≥ a, f y = 0) (hx : a ≤ x) : deriv f x = 0 := by
  have hgt : ∀ y > a, deriv f y = 0 := by
    intro y hy
    have hev : f =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact h0 z hz.le
    simpa using hev.deriv_eq
  rcases lt_or_eq_of_le hx with h | rfl
  · exact hgt x h
  · have ht1 : Tendsto (deriv f) (𝓝[>] a) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hgt y hy).symm)
    have ht2 : Tendsto (deriv f) (𝓝[>] a) (𝓝 (deriv f a)) :=
      (hf.continuous_deriv le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht2 ht1

private lemma bumpCutoff_zero_notMem_Ioo {c rIn δ : ℝ} (hrIn : 0 < rIn) (hr : rIn < δ)
    {t : ℝ} (ht : t ∉ Ioo (c - δ) (c + δ)) : bumpCutoff c rIn δ hrIn hr t = 0 := by
  apply bumpCutoff_eq_zero
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  exact ht ⟨by linarith [hlt.1], by linarith [hlt.2]⟩

private lemma deriv_bumpCutoff_zero_notMem_Ioo {c rIn δ : ℝ} (hrIn : 0 < rIn) (hr : rIn < δ)
    {t : ℝ} (ht : t ∉ Ioo (c - δ) (c + δ)) : deriv (bumpCutoff c rIn δ hrIn hr) t = 0 := by
  have hc1 : ContDiff ℝ 1 (bumpCutoff c rIn δ hrIn hr) :=
    (bumpCutoff_contDiff hrIn hr).of_le (mod_cast le_top)
  by_cases h1 : t ≤ c - δ
  · exact deriv_eq_zero_of_Iic hc1
      (fun y hy ↦ bumpCutoff_eq_zero hrIn hr (le_trans (by linarith) (neg_le_abs (y - c)))) h1
  · push Not at h1
    exact deriv_eq_zero_of_Ici hc1
      (fun y hy ↦ bumpCutoff_eq_zero hrIn hr (le_trans (by linarith) (le_abs_self (y - c))))
      (le_of_not_gt fun hlt ↦ ht ⟨h1, hlt⟩)

private lemma integral_Ioi_zero_eq_intervalIntegral_of_zero_outside
    {L : ℝ → ℝ} {t₀ δ : ℝ} (hpos : 0 ≤ t₀ - δ) (hδ : 0 < δ)
    (hL_out : ∀ t ∉ Ioo (t₀ - δ) (t₀ + δ), L t = 0)
    (hL_ii : IntervalIntegrable L volume (t₀ - δ) (t₀ + δ)) :
    ∫ t in Set.Ioi (0 : ℝ), L t = ∫ t in (t₀ - δ)..(t₀ + δ), L t := by
  have h1 : ∫ t in Set.Ioi (0 : ℝ), L t = ∫ t in (0 : ℝ)..(t₀ + δ), L t :=
    integral_Ioi_eq_intervalIntegral (by linarith) fun t ht ↦ hL_out t (fun h ↦ by linarith [h.2])
  have h0_ii : IntervalIntegrable L volume 0 (t₀ - δ) :=
    (intervalIntegrable_const (c := 0)).congr fun t ht ↦ by
      rw [uIoc_of_le hpos] at ht
      exact (hL_out t (fun h ↦ by linarith [h.1, ht.2])).symm
  have h0_eq : ∫ t in (0 : ℝ)..(t₀ - δ), L t = 0 := by
    have hc := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := t₀ - δ)
      (f := L) (g := fun _ ↦ (0 : ℝ)) (by
        rw [uIcc_of_le hpos]
        exact fun t ht ↦ hL_out t (fun h ↦ by linarith [h.1, ht.2]))
    simpa using hc
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals h0_ii hL_ii, h0_eq, zero_add]

private lemma deriv_add_nonpos_of_rect_bump_integral_eq_zero
    {u f : ℝ → ℝ → ℝ} {t₀ x₀ δ_max : ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hδ_max : 0 < δ_max)
    (hrect : ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ δ_max →
      let χ := bumpCutoff t₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
      let ψ := bumpCutoff x₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
      ∫ t in (t₀ - δ)..(t₀ + δ),
        (∫ x in (x₀ - δ)..(x₀ + δ),
          (u t x * deriv χ t * ψ x + f t x * χ t * deriv ψ x)) = 0) :
    deriv (fun s ↦ u s x₀) t₀ + deriv (fun y ↦ f t₀ y) x₀ ≤ 0 := by
  set G : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ u s p.2) p.1 + deriv (fun y ↦ f p.1 y) p.2
  have hG_cont : Continuous G :=
    (continuous_partial_time hu).add (continuous_partial_space hf)
  change G (t₀, x₀) ≤ 0
  by_contra hlt
  push Not at hlt
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.continuousAt_iff.mp (hG_cont.continuousAt (x := (t₀, x₀)))
      (G (t₀, x₀) / 2) (half_pos hlt)
  set δ : ℝ := min (η / 2) δ_max
  have hδ_pos : 0 < δ := lt_min (half_pos hη_pos) hδ_max
  have hδ_le : δ ≤ δ_max := min_le_right _ _
  have hle_η : δ ≤ η / 2 := min_le_left _ _
  have hG_pos : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), 0 < G (t, x) := by
    rintro t ⟨ht1, ht2⟩ x ⟨hx1, hx2⟩
    have hdt : dist t t₀ < η := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    have hdx : dist x x₀ < η := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    have hdiff := hη (show dist (t, x) (t₀, x₀) < η by rw [Prod.dist_eq]; exact max_lt hdt hdx)
    rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
    linarith [hdiff.1]
  let χ : ℝ → ℝ := bumpCutoff t₀ (δ / 2) δ (half_pos hδ_pos) (half_lt_self hδ_pos)
  let ψ : ℝ → ℝ := bumpCutoff x₀ (δ / 2) δ (half_pos hδ_pos) (half_lt_self hδ_pos)
  have hχc : ContDiff ℝ 1 χ := (bumpCutoff_contDiff _ _).of_le (mod_cast le_top)
  have hψc : ContDiff ℝ 1 ψ := (bumpCutoff_contDiff _ _).of_le (mod_cast le_top)
  have hweak_rect :
      ∫ t in (t₀ - δ)..(t₀ + δ),
        (∫ x in (x₀ - δ)..(x₀ + δ),
          (u t x * deriv χ t * ψ x + f t x * χ t * deriv ψ x)) = 0 :=
    hrect δ hδ_pos hδ_le
  set H : ℝ → ℝ := fun s ↦ ∫ x in (x₀ - δ)..(x₀ + δ), u s x * χ s * ψ x
  have hH_deriv : ∀ t : ℝ,
      HasDerivAt H
        (∫ x in (x₀ - δ)..(x₀ + δ),
          (deriv (fun τ ↦ u τ x) t * χ t * ψ x + u t x * deriv χ t * ψ x)) t := by
    intro t
    have hm := moving_upper_integral_hasDerivAt (A := x₀ - δ) (B := x₀ + δ)
      (Φ := fun _ ↦ x₀ + δ) hδ_pos hu hχc hψc contDiff_const
      ⟨le_rfl, by linarith⟩ (Eventually.of_forall fun _ ↦ ⟨by linarith, le_rfl⟩) (t := t)
    simpa [H, deriv_const] using hm
  have hdH_cont : ContinuousOn
      (fun t ↦ ∫ x in (x₀ - δ)..(x₀ + δ),
        (deriv (fun τ ↦ u τ x) t * χ t * ψ x + u t x * deriv χ t * ψ x))
      (Icc (t₀ - δ) (t₀ + δ)) := by
    refine intervalIntegral.continuousOn_integral_of_continuousOn
      (A := x₀ - δ) (B := x₀ + δ) ?_ continuousOn_const continuousOn_const
      (fun _ _ ↦ ⟨le_rfl, by linarith⟩) (fun _ _ ↦ ⟨by linarith, le_rfl⟩)
    exact ((((continuous_partial_time hu).comp (continuous_snd.prodMk continuous_fst)).mul
      (hχc.continuous.comp continuous_snd) |>.mul (hψc.continuous.comp continuous_fst)).add
      (((hu.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
        ((hχc.continuous_deriv le_rfl).comp continuous_snd)).mul
          (hψc.continuous.comp continuous_fst))).continuousOn
  have hH_ftc :
      ∫ t in (t₀ - δ)..(t₀ + δ),
        (∫ x in (x₀ - δ)..(x₀ + δ),
          (deriv (fun τ ↦ u τ x) t * χ t * ψ x + u t x * deriv χ t * ψ x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H)
      (fun t _ ↦ hH_deriv t) (hdH_cont.intervalIntegrable_of_Icc (by linarith))]
    have hχ_lo : χ (t₀ - δ) = 0 := bumpCutoff_eq_zero _ _ (by simp [abs_of_pos hδ_pos])
    have hχ_hi : χ (t₀ + δ) = 0 := bumpCutoff_eq_zero _ _ (by simp [abs_of_pos hδ_pos])
    simp [H, hχ_lo, hχ_hi]
  have hsp_zero : ∀ t : ℝ,
      ∫ x in (x₀ - δ)..(x₀ + δ),
        (deriv (fun y ↦ f t y) x * χ t * ψ x + f t x * χ t * deriv ψ x) = 0 := by
    intro t
    have hf1 : ContDiff ℝ 1 (fun y ↦ f t y) := hf.comp (contDiff_const.prodMk contDiff_id)
    have hψ_lo : ψ (x₀ - δ) = 0 := bumpCutoff_eq_zero _ _ (by simp [abs_of_pos hδ_pos])
    have hψ_hi : ψ (x₀ + δ) = 0 := bumpCutoff_eq_zero _ _ (by simp [abs_of_pos hδ_pos])
    rw [spatial_flux_ftc hf1 hψc, hψ_lo, hψ_hi]
    ring
  have hsplit_t : ∀ t : ℝ,
      (∫ x in (x₀ - δ)..(x₀ + δ),
        (deriv (fun τ ↦ u τ x) t * χ t * ψ x + u t x * deriv χ t * ψ x)) =
      (∫ x in (x₀ - δ)..(x₀ + δ), G (t, x) * (χ t * ψ x)) +
        (∫ x in (x₀ - δ)..(x₀ + δ),
          (u t x * deriv χ t * ψ x + f t x * χ t * deriv ψ x)) := by
    intro t
    have h1 := hsp_zero t
    have hsum :
        (∫ x in (x₀ - δ)..(x₀ + δ),
          (deriv (fun τ ↦ u τ x) t * χ t * ψ x + u t x * deriv χ t * ψ x)) +
        (∫ x in (x₀ - δ)..(x₀ + δ),
          (deriv (fun y ↦ f t y) x * χ t * ψ x + f t x * χ t * deriv ψ x)) =
        (∫ x in (x₀ - δ)..(x₀ + δ), G (t, x) * (χ t * ψ x)) +
        (∫ x in (x₀ - δ)..(x₀ + δ),
          (u t x * deriv χ t * ψ x + f t x * χ t * deriv ψ x)) := by
      rw [← intervalIntegral.integral_add
        (f := fun x ↦ deriv (fun τ ↦ u τ x) t * χ t * ψ x + u t x * deriv χ t * ψ x)
        (g := fun x ↦ deriv (fun y ↦ f t y) x * χ t * ψ x + f t x * χ t * deriv ψ x)
        (Continuous.intervalIntegrable ((((continuous_partial_time hu).comp
          (continuous_const.prodMk continuous_id)).mul continuous_const |>.mul hψc.continuous).add
          ((hu.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const
            |>.mul hψc.continuous)) _ _)
        (Continuous.intervalIntegrable ((((continuous_partial_space hf).comp
          (continuous_const.prodMk continuous_id)).mul continuous_const |>.mul hψc.continuous).add
          ((hf.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const
            |>.mul (hψc.continuous_deriv le_rfl))) _ _),
        ← intervalIntegral.integral_add
          (f := fun x ↦ G (t, x) * (χ t * ψ x))
          (g := fun x ↦ u t x * deriv χ t * ψ x + f t x * χ t * deriv ψ x)
          (Continuous.intervalIntegrable ((hG_cont.comp
            (continuous_const.prodMk continuous_id)).mul
              (continuous_const.mul hψc.continuous)) _ _)
          (Continuous.intervalIntegrable (((hu.continuous.comp
            (continuous_const.prodMk continuous_id)).mul continuous_const
              |>.mul hψc.continuous).add
            ((hf.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const
              |>.mul (hψc.continuous_deriv le_rfl))) _ _)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [G]
      ring
    linarith
  set Q : ℝ → ℝ := fun t ↦ ∫ x in (x₀ - δ)..(x₀ + δ), G (t, x) * (χ t * ψ x)
  have hQ_cont : ContinuousOn Q (Icc (t₀ - δ) (t₀ + δ)) := by
    refine intervalIntegral.continuousOn_integral_of_continuousOn
      (A := x₀ - δ) (B := x₀ + δ) ?_ continuousOn_const continuousOn_const
      (fun _ _ ↦ ⟨le_rfl, by linarith⟩) (fun _ _ ↦ ⟨by linarith, le_rfl⟩)
    exact ((hG_cont.comp (continuous_snd.prodMk continuous_fst)).mul
      ((hχc.continuous.comp continuous_snd).mul
        (hψc.continuous.comp continuous_fst))).continuousOn
  have hW_cont : ContinuousOn
      (fun t ↦ ∫ x in (x₀ - δ)..(x₀ + δ),
        (u t x * deriv χ t * ψ x + f t x * χ t * deriv ψ x))
      (Icc (t₀ - δ) (t₀ + δ)) := by
    refine intervalIntegral.continuousOn_integral_of_continuousOn
      (A := x₀ - δ) (B := x₀ + δ) ?_ continuousOn_const continuousOn_const
      (fun _ _ ↦ ⟨le_rfl, by linarith⟩) (fun _ _ ↦ ⟨by linarith, le_rfl⟩)
    exact ((((hu.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
      ((hχc.continuous_deriv le_rfl).comp continuous_snd)).mul
        (hψc.continuous.comp continuous_fst)).add
      (((hf.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
        (hχc.continuous.comp continuous_snd)).mul
          ((hψc.continuous_deriv le_rfl).comp continuous_fst))).continuousOn
  have hQ_int_zero : ∫ t in (t₀ - δ)..(t₀ + δ), Q t = 0 := by
    have h1 := hH_ftc
    rw [intervalIntegral.integral_congr (g := fun t ↦ Q t +
      ∫ x in (x₀ - δ)..(x₀ + δ), (u t x * deriv χ t * ψ x + f t x * χ t * deriv ψ x))
      (fun t _ ↦ hsplit_t t),
      intervalIntegral.integral_add
        (hQ_cont.intervalIntegrable_of_Icc (by linarith))
        (hW_cont.intervalIntegrable_of_Icc (by linarith)),
      hweak_rect, add_zero] at h1
    exact h1
  have hχ_t₀ : χ t₀ = 1 := bumpCutoff_eq_one _ _ (by simp [le_of_lt (half_pos hδ_pos)])
  have hψ_x₀ : ψ x₀ = 1 := bumpCutoff_eq_one _ _ (by simp [le_of_lt (half_pos hδ_pos)])
  have hQ_nonneg : ∀ t ∈ Ioc (t₀ - δ) (t₀ + δ), 0 ≤ Q t := by
    intro t ht
    refine intervalIntegral.integral_nonneg (by linarith) fun x hx ↦ ?_
    exact mul_nonneg (hG_pos t (Ioc_subset_Icc_self ht) x hx).le
      (mul_nonneg (bumpCutoff_nonneg _ _ t) (bumpCutoff_nonneg _ _ x))
  have hQ_t₀_pos : 0 < Q t₀ := by
    simpa [Q] using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ ↦ (0 : ℝ)) (g := fun x ↦ G (t₀, x) * (χ t₀ * ψ x))
      (by linarith) continuousOn_const
      ((hG_cont.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_const.mul hψc.continuous)).continuousOn
      (fun x hx ↦ mul_nonneg
        (hG_pos t₀ ⟨by linarith, by linarith⟩ x (Ioc_subset_Icc_self hx)).le
        (mul_nonneg (bumpCutoff_nonneg _ _ t₀) (bumpCutoff_nonneg _ _ x)))
      ⟨x₀, ⟨by linarith, by linarith⟩, by
        simp only [hχ_t₀, hψ_x₀, mul_one]
        exact hG_pos t₀ ⟨by linarith, by linarith⟩ x₀ ⟨by linarith, by linarith⟩⟩
  have hQ_int_pos : 0 < ∫ t in (t₀ - δ)..(t₀ + δ), Q t := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ ↦ (0 : ℝ)) (g := Q)
      (by linarith) continuousOn_const hQ_cont hQ_nonneg
      ⟨t₀, ⟨by linarith, by linarith⟩, hQ_t₀_pos⟩
  linarith

private lemma deriv_add_eq_zero_of_rect_bump_integral_eq_zero
    {u f : ℝ → ℝ → ℝ} {t₀ x₀ δ_max : ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hδ_max : 0 < δ_max)
    (hrect : ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ δ_max →
      let χ := bumpCutoff t₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
      let ψ := bumpCutoff x₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
      ∫ t in (t₀ - δ)..(t₀ + δ),
        (∫ x in (x₀ - δ)..(x₀ + δ),
          (u t x * deriv χ t * ψ x + f t x * χ t * deriv ψ x)) = 0) :
    deriv (fun s ↦ u s x₀) t₀ + deriv (fun y ↦ f t₀ y) x₀ = 0 := by
  have hle : deriv (fun s ↦ u s x₀) t₀ + deriv (fun y ↦ f t₀ y) x₀ ≤ 0 :=
    deriv_add_nonpos_of_rect_bump_integral_eq_zero hu hf hδ_max hrect
  have hge_neg : deriv (fun s ↦ -u s x₀) t₀ + deriv (fun y ↦ -f t₀ y) x₀ ≤ 0 := by
    refine deriv_add_nonpos_of_rect_bump_integral_eq_zero
      (u := fun t x ↦ -u t x) (f := fun t x ↦ -f t x)
      (show ContDiff ℝ 1 (Function.uncurry fun t x ↦ -u t x) from hu.neg)
      (show ContDiff ℝ 1 (Function.uncurry fun t x ↦ -f t x) from hf.neg)
      hδ_max fun δ hδ hδ_le ↦ ?_
    dsimp only
    let χ := bumpCutoff t₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
    let ψ := bumpCutoff x₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
    have hcongr :
        (∫ t in (t₀ - δ)..(t₀ + δ),
          ∫ x in (x₀ - δ)..(x₀ + δ),
            (-u t x * deriv χ t * ψ x + -f t x * χ t * deriv ψ x)) =
        -(∫ t in (t₀ - δ)..(t₀ + δ),
          ∫ x in (x₀ - δ)..(x₀ + δ),
            (u t x * deriv χ t * ψ x + f t x * χ t * deriv ψ x)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hcongr, hrect δ hδ hδ_le, neg_zero]
  rw [show (fun s ↦ -u s x₀) = -fun s ↦ u s x₀ from rfl,
    show (fun y ↦ -f t₀ y) = -fun y ↦ f t₀ y from rfl, deriv.neg, deriv.neg] at hge_neg
  linarith

private lemma interior_conservationLaw_left_of_weak
    {Φ a u₀ : ℝ → ℝ} {uₘ uₚ fₘ fₚ : ℝ → ℝ → ℝ}
    (hΦ : Continuous Φ)
    (huₘ : ContDiff ℝ 1 (Function.uncurry uₘ))
    (hfₘ : ContDiff ℝ 1 (Function.uncurry fₘ))
    (hweak : ∀ φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ),
      (∫ t in Set.Ioi (0 : ℝ),
          (∫ x in Set.Iio (Φ t),
            uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x) +
          (∫ x in Set.Ioi (Φ t),
            uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x)) +
        (∫ t in Set.Ioi (0 : ℝ), a t * tangentialDeriv Φ φ t) +
        (∫ x : ℝ, u₀ x * φ (0, x)) +
        a 0 * φ (0, 0) = 0)
    {t₀ x₀ : ℝ} (ht₀ : 0 < t₀) (hx₀ : x₀ < Φ t₀) :
    deriv (fun s ↦ uₘ s x₀) t₀ + deriv (fun y ↦ fₘ t₀ y) x₀ = 0 := by
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.continuousAt_iff.mp (hΦ.continuousAt (x := t₀))
      ((Φ t₀ - x₀) / 2) (half_pos (sub_pos.mpr hx₀))
  set δ_max : ℝ := min (min (η / 2) (t₀ / 2)) ((Φ t₀ - x₀) / 4)
  have hδ_max_pos : 0 < δ_max :=
    lt_min (lt_min (half_pos hη_pos) (half_pos ht₀)) (by linarith)
  refine deriv_add_eq_zero_of_rect_bump_integral_eq_zero huₘ hfₘ hδ_max_pos fun δ hδ hδ_le ↦ ?_
  have hle_η : δ ≤ η / 2 := le_trans hδ_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hle_t₀ : δ ≤ t₀ / 2 := le_trans hδ_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hle_gap : δ ≤ (Φ t₀ - x₀) / 4 := le_trans hδ_le (min_le_right _ _)
  have hΦ_sep : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), x₀ + δ < Φ t := by
    rintro t ⟨ht1, ht2⟩
    have hdt : dist t t₀ < η := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    have hdΦ := hη hdt
    rw [Real.dist_eq, abs_sub_lt_iff] at hdΦ
    linarith [hdΦ.1]
  let χ : ℝ → ℝ := bumpCutoff t₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
  let ψ : ℝ → ℝ := bumpCutoff x₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
  have hχc : ContDiff ℝ 1 χ := bumpCutoff_contDiff_one _ _
  have hψc : ContDiff ℝ 1 ψ := bumpCutoff_contDiff_one _ _
  let φ_test : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) :=
    bumpProductTestFunction t₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
      x₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
  let φ : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * ψ p.2
  have hχ_out : ∀ t ∉ Ioo (t₀ - δ) (t₀ + δ), χ t = 0 :=
    fun _ ht ↦ bumpCutoff_zero_notMem_Ioo _ _ ht
  have hdχ_out : ∀ t ∉ Ioo (t₀ - δ) (t₀ + δ), deriv χ t = 0 :=
    fun _ ht ↦ deriv_bumpCutoff_zero_notMem_Ioo _ _ ht
  have hψ_zero : ∀ x : ℝ, δ ≤ |x - x₀| → ψ x = 0 := fun x hx ↦ bumpCutoff_eq_zero _ _ hx
  have hdψ_le : ∀ x ≤ x₀ - δ, deriv ψ x = 0 :=
    fun x hx ↦ deriv_eq_zero_of_Iic hψc
      (fun y hy ↦ hψ_zero y (le_trans (by linarith) (neg_le_abs (y - x₀)))) hx
  have hdψ_ge : ∀ x ≥ x₀ + δ, deriv ψ x = 0 :=
    fun x hx ↦ deriv_eq_zero_of_Ici hψc
      (fun y hy ↦ hψ_zero y (le_trans (by linarith) (le_abs_self (y - x₀)))) hx
  have hφ_curve : ∀ s : ℝ, φ (s, Φ s) = 0 := by
    intro s
    by_cases hs : s ∈ Icc (t₀ - δ) (t₀ + δ)
    · have hsep := hΦ_sep s hs
      simp [φ, hψ_zero (Φ s) (le_trans (by linarith) (le_abs_self (Φ s - x₀)))]
    · simp [φ, hχ_out s (fun h ↦ hs (Ioo_subset_Icc_self h))]
  have htan0 : ∀ t : ℝ, tangentialDeriv Φ φ t = 0 := fun t ↦ by
    rw [tangentialDeriv_def]; simp [hφ_curve]
  have hχ0 : χ 0 = 0 := bumpCutoff_eq_zero _ _ (by rw [zero_sub, abs_neg, abs_of_pos ht₀]; linarith)
  have hφ0 : ∀ x : ℝ, φ (0, x) = 0 := fun x ↦ by simp [φ, hχ0]
  have hright0 : ∀ t : ℝ,
      ∫ x in Set.Ioi (Φ t),
        (uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x) = 0 := by
    intro t
    by_cases ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)
    · have hsep := hΦ_sep t (Ioo_subset_Icc_self ht)
      have hc : ∫ x in Set.Ioi (Φ t),
          (uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x) =
          ∫ _ in Set.Ioi (Φ t), (0 : ℝ) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hge : x ≥ x₀ + δ := by linarith [mem_Ioi.mp hx]
        simp [φ, deriv_product_space hψc,
          hψ_zero x (le_trans (by linarith) (le_abs_self (x - x₀))), hdψ_ge x hge]
      simpa using hc
    · simp [φ, deriv_product_time hχc, hχ_out t ht, hdχ_out t ht]
  set L : ℝ → ℝ := fun t ↦
    ∫ x in Set.Iio (Φ t),
      (uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x)
  have hL_on : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      L t = ∫ x in (x₀ - δ)..(x₀ + δ), (uₘ t x * deriv χ t * ψ x + fₘ t x * χ t * deriv ψ x) := by
    intro t ht
    have hsep := hΦ_sep t ht
    have h1 : L t = ∫ x in (x₀ - δ)..(Φ t),
        (uₘ t x * deriv χ t * ψ x + fₘ t x * χ t * deriv ψ x) := by
      dsimp [L]
      rw [integral_Iio_eq_intervalIntegral (a := x₀ - δ) (by linarith) fun x hx ↦ by
        simp [φ, deriv_product_space hψc,
          hψ_zero x (le_trans (by linarith) (neg_le_abs (x - x₀))), hdψ_le x hx]]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [φ, deriv_product_time hχc, deriv_product_space hψc]
      ring
    have hc_int : Continuous
        (fun x ↦ uₘ t x * deriv χ t * ψ x + fₘ t x * χ t * deriv ψ x) :=
      (((huₘ.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul
        hψc.continuous).add
        (((hfₘ.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul
          (hψc.continuous_deriv le_rfl))
    have htail :
        ∫ x in (x₀ + δ)..(Φ t), (uₘ t x * deriv χ t * ψ x + fₘ t x * χ t * deriv ψ x) = 0 := by
      have hc := intervalIntegral.integral_congr (μ := volume) (a := x₀ + δ) (b := Φ t)
        (f := fun x ↦ uₘ t x * deriv χ t * ψ x + fₘ t x * χ t * deriv ψ x)
        (g := fun _ ↦ (0 : ℝ)) (by
          rw [uIcc_of_le hsep.le]
          intro x hx
          simp [hψ_zero x (le_trans (by linarith [hx.1]) (le_abs_self (x - x₀))), hdψ_ge x hx.1])
      simpa using hc
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
      (hc_int.intervalIntegrable (x₀ - δ) (x₀ + δ))
      (hc_int.intervalIntegrable (x₀ + δ) (Φ t)), htail, add_zero]
  have hL_out : ∀ t : ℝ, t ∉ Ioo (t₀ - δ) (t₀ + δ) → L t = 0 := by
    intro t ht
    dsimp [L]
    simp [φ, deriv_product_time hχc, hχ_out t ht, hdχ_out t ht]
  have hW_cont : ContinuousOn
      (fun t ↦ ∫ x in (x₀ - δ)..(x₀ + δ), (uₘ t x * deriv χ t * ψ x + fₘ t x * χ t * deriv ψ x))
      (Icc (t₀ - δ) (t₀ + δ)) := by
    refine intervalIntegral.continuousOn_integral_of_continuousOn
      (A := x₀ - δ) (B := x₀ + δ) ?_ continuousOn_const continuousOn_const
      (fun _ _ ↦ ⟨le_rfl, by linarith⟩) (fun _ _ ↦ ⟨by linarith, le_rfl⟩)
    exact ((((huₘ.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
      ((hχc.continuous_deriv le_rfl).comp continuous_snd)).mul
        (hψc.continuous.comp continuous_fst)).add
      (((hfₘ.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
        (hχc.continuous.comp continuous_snd)).mul
          ((hψc.continuous_deriv le_rfl).comp continuous_fst))).continuousOn
  have hL_ii : IntervalIntegrable L volume (t₀ - δ) (t₀ + δ) :=
    (hW_cont.intervalIntegrable_of_Icc (by linarith)).congr fun t ht ↦
      (hL_on t (Ioc_subset_Icc_self (by rwa [uIoc_of_le (by linarith)] at ht))).symm
  have hIoi_L := integral_Ioi_zero_eq_intervalIntegral_of_zero_outside
    (by linarith) hδ hL_out hL_ii
  have hw := hweak φ_test
  have hcoe : (φ_test : ℝ × ℝ → ℝ) = φ := rfl
  simp only [hcoe, hright0, htan0, hφ0, mul_zero, add_zero, MeasureTheory.integral_zero] at hw
  change ∫ t in Set.Ioi (0 : ℝ), L t = 0 at hw
  rw [hIoi_L, intervalIntegral.integral_congr (by
    rw [uIcc_of_le (by linarith)]; exact hL_on)] at hw
  exact hw

private lemma interior_conservationLaw_right_of_weak
    {Φ a u₀ : ℝ → ℝ} {uₘ uₚ fₘ fₚ : ℝ → ℝ → ℝ}
    (hΦ : Continuous Φ)
    (huₚ : ContDiff ℝ 1 (Function.uncurry uₚ))
    (hfₚ : ContDiff ℝ 1 (Function.uncurry fₚ))
    (hweak : ∀ φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ),
      (∫ t in Set.Ioi (0 : ℝ),
          (∫ x in Set.Iio (Φ t),
            uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x) +
          (∫ x in Set.Ioi (Φ t),
            uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x)) +
        (∫ t in Set.Ioi (0 : ℝ), a t * tangentialDeriv Φ φ t) +
        (∫ x : ℝ, u₀ x * φ (0, x)) +
        a 0 * φ (0, 0) = 0)
    {t₀ x₀ : ℝ} (ht₀ : 0 < t₀) (hx₀ : Φ t₀ < x₀) :
    deriv (fun s ↦ uₚ s x₀) t₀ + deriv (fun y ↦ fₚ t₀ y) x₀ = 0 := by
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.continuousAt_iff.mp (hΦ.continuousAt (x := t₀))
      ((x₀ - Φ t₀) / 2) (half_pos (sub_pos.mpr hx₀))
  set δ_max : ℝ := min (min (η / 2) (t₀ / 2)) ((x₀ - Φ t₀) / 4)
  have hδ_max_pos : 0 < δ_max :=
    lt_min (lt_min (half_pos hη_pos) (half_pos ht₀)) (by linarith)
  refine deriv_add_eq_zero_of_rect_bump_integral_eq_zero huₚ hfₚ hδ_max_pos fun δ hδ hδ_le ↦ ?_
  have hle_η : δ ≤ η / 2 := le_trans hδ_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hle_t₀ : δ ≤ t₀ / 2 := le_trans hδ_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hle_gap : δ ≤ (x₀ - Φ t₀) / 4 := le_trans hδ_le (min_le_right _ _)
  have hΦ_sep : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), Φ t < x₀ - δ := by
    rintro t ⟨ht1, ht2⟩
    have hdt : dist t t₀ < η := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    have hdΦ := hη hdt
    rw [Real.dist_eq, abs_sub_lt_iff] at hdΦ
    linarith [hdΦ.2]
  let χ : ℝ → ℝ := bumpCutoff t₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
  let ψ : ℝ → ℝ := bumpCutoff x₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
  have hχc : ContDiff ℝ 1 χ := bumpCutoff_contDiff_one _ _
  have hψc : ContDiff ℝ 1 ψ := bumpCutoff_contDiff_one _ _
  let φ_test : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) :=
    bumpProductTestFunction t₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
      x₀ (δ / 2) δ (half_pos hδ) (half_lt_self hδ)
  let φ : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * ψ p.2
  have hχ_out : ∀ t ∉ Ioo (t₀ - δ) (t₀ + δ), χ t = 0 :=
    fun _ ht ↦ bumpCutoff_zero_notMem_Ioo _ _ ht
  have hdχ_out : ∀ t ∉ Ioo (t₀ - δ) (t₀ + δ), deriv χ t = 0 :=
    fun _ ht ↦ deriv_bumpCutoff_zero_notMem_Ioo _ _ ht
  have hψ_zero : ∀ x : ℝ, δ ≤ |x - x₀| → ψ x = 0 := fun x hx ↦ bumpCutoff_eq_zero _ _ hx
  have hdψ_le : ∀ x ≤ x₀ - δ, deriv ψ x = 0 :=
    fun x hx ↦ deriv_eq_zero_of_Iic hψc
      (fun y hy ↦ hψ_zero y (le_trans (by linarith) (neg_le_abs (y - x₀)))) hx
  have hdψ_ge : ∀ x ≥ x₀ + δ, deriv ψ x = 0 :=
    fun x hx ↦ deriv_eq_zero_of_Ici hψc
      (fun y hy ↦ hψ_zero y (le_trans (by linarith) (le_abs_self (y - x₀)))) hx
  have hφ_curve : ∀ s : ℝ, φ (s, Φ s) = 0 := by
    intro s
    by_cases hs : s ∈ Icc (t₀ - δ) (t₀ + δ)
    · have hsep := hΦ_sep s hs
      simp [φ, hψ_zero (Φ s) (le_trans (by linarith) (neg_le_abs (Φ s - x₀)))]
    · simp [φ, hχ_out s (fun h ↦ hs (Ioo_subset_Icc_self h))]
  have htan0 : ∀ t : ℝ, tangentialDeriv Φ φ t = 0 := fun t ↦ by
    rw [tangentialDeriv_def]; simp [hφ_curve]
  have hχ0 : χ 0 = 0 := bumpCutoff_eq_zero _ _ (by rw [zero_sub, abs_neg, abs_of_pos ht₀]; linarith)
  have hφ0 : ∀ x : ℝ, φ (0, x) = 0 := fun x ↦ by simp [φ, hχ0]
  have hleft0 : ∀ t : ℝ,
      ∫ x in Set.Iio (Φ t),
        (uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x) = 0 := by
    intro t
    by_cases ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)
    · have hsep := hΦ_sep t (Ioo_subset_Icc_self ht)
      have hc : ∫ x in Set.Iio (Φ t),
          (uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x) =
          ∫ _ in Set.Iio (Φ t), (0 : ℝ) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
        have hle : x ≤ x₀ - δ := by linarith [mem_Iio.mp hx]
        simp [φ, deriv_product_space hψc,
          hψ_zero x (le_trans (by linarith) (neg_le_abs (x - x₀))), hdψ_le x hle]
      simpa using hc
    · simp [φ, deriv_product_time hχc, hχ_out t ht, hdχ_out t ht]
  set R_int : ℝ → ℝ := fun t ↦
    ∫ x in Set.Ioi (Φ t),
      (uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x)
  have hR_on : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      R_int t =
        ∫ x in (x₀ - δ)..(x₀ + δ), (uₚ t x * deriv χ t * ψ x + fₚ t x * χ t * deriv ψ x) := by
    intro t ht
    have hsep := hΦ_sep t ht
    have h1 : R_int t = ∫ x in (Φ t)..(x₀ + δ),
        (uₚ t x * deriv χ t * ψ x + fₚ t x * χ t * deriv ψ x) := by
      dsimp [R_int]
      rw [integral_Ioi_eq_intervalIntegral (b := x₀ + δ) (by linarith) fun x hx ↦ by
        simp [φ, deriv_product_space hψc,
          hψ_zero x (le_trans (by linarith) (le_abs_self (x - x₀))), hdψ_ge x hx]]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [φ, deriv_product_time hχc, deriv_product_space hψc]
      ring
    have hc_int : Continuous
        (fun x ↦ uₚ t x * deriv χ t * ψ x + fₚ t x * χ t * deriv ψ x) :=
      (((huₚ.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul
        hψc.continuous).add
        (((hfₚ.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul
          (hψc.continuous_deriv le_rfl))
    have hhead :
        ∫ x in (Φ t)..(x₀ - δ), (uₚ t x * deriv χ t * ψ x + fₚ t x * χ t * deriv ψ x) = 0 := by
      have hc := intervalIntegral.integral_congr (μ := volume) (a := Φ t) (b := x₀ - δ)
        (f := fun x ↦ uₚ t x * deriv χ t * ψ x + fₚ t x * χ t * deriv ψ x)
        (g := fun _ ↦ (0 : ℝ)) (by
          rw [uIcc_of_le hsep.le]
          intro x hx
          simp [hψ_zero x (le_trans (by linarith [hx.2]) (neg_le_abs (x - x₀))), hdψ_le x hx.2])
      simpa using hc
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
      (hc_int.intervalIntegrable (Φ t) (x₀ - δ))
      (hc_int.intervalIntegrable (x₀ - δ) (x₀ + δ)), hhead, zero_add]
  have hR_out : ∀ t : ℝ, t ∉ Ioo (t₀ - δ) (t₀ + δ) → R_int t = 0 := by
    intro t ht
    dsimp [R_int]
    simp [φ, deriv_product_time hχc, hχ_out t ht, hdχ_out t ht]
  have hW_cont : ContinuousOn
      (fun t ↦ ∫ x in (x₀ - δ)..(x₀ + δ), (uₚ t x * deriv χ t * ψ x + fₚ t x * χ t * deriv ψ x))
      (Icc (t₀ - δ) (t₀ + δ)) := by
    refine intervalIntegral.continuousOn_integral_of_continuousOn
      (A := x₀ - δ) (B := x₀ + δ) ?_ continuousOn_const continuousOn_const
      (fun _ _ ↦ ⟨le_rfl, by linarith⟩) (fun _ _ ↦ ⟨by linarith, le_rfl⟩)
    exact ((((huₚ.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
      ((hχc.continuous_deriv le_rfl).comp continuous_snd)).mul
        (hψc.continuous.comp continuous_fst)).add
      (((hfₚ.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
        (hχc.continuous.comp continuous_snd)).mul
          ((hψc.continuous_deriv le_rfl).comp continuous_fst))).continuousOn
  have hR_ii : IntervalIntegrable R_int volume (t₀ - δ) (t₀ + δ) :=
    (hW_cont.intervalIntegrable_of_Icc (by linarith)).congr fun t ht ↦
      (hR_on t (Ioc_subset_Icc_self (by rwa [uIoc_of_le (by linarith)] at ht))).symm
  have hIoi_R := integral_Ioi_zero_eq_intervalIntegral_of_zero_outside
    (by linarith) hδ hR_out hR_ii
  have hw := hweak φ_test
  have hcoe : (φ_test : ℝ × ℝ → ℝ) = φ := rfl
  simp only [hcoe, hleft0, zero_add, htan0, hφ0, mul_zero, add_zero,
    MeasureTheory.integral_zero] at hw
  change ∫ t in Set.Ioi (0 : ℝ), R_int t = 0 at hw
  rw [hIoi_R, intervalIntegral.integral_congr (by
    rw [uIcc_of_le (by linarith)]; exact hR_on)] at hw
  exact hw

/-! ### General Scalar Moving-Interface Rankine–Hugoniot Law and Theorem 1 -/

/-- General moving-interface Rankine–Hugoniot jump law: if a scalar conservation law with `C^1`
side densities `u_±` and fluxes `f_±` holds in the singular-shock weak form against all smooth
compactly supported test functions `φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ)` with `C^1` interface `x = Φ(t)`
and `C^1` singular amplitude `a(t)`, then `a'(t) = -[f]|_{x = Φ(t)} + [u]|_{x = Φ(t)} Φ'(t)` for
all `t > 0`. -/
theorem generalizedRH_conservationLaw {Φ a u₀ : ℝ → ℝ} {uₘ uₚ fₘ fₚ : ℝ → ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (ha : ContDiff ℝ 1 a)
    (huₘ : ContDiff ℝ 1 (Function.uncurry uₘ)) (huₚ : ContDiff ℝ 1 (Function.uncurry uₚ))
    (hfₘ : ContDiff ℝ 1 (Function.uncurry fₘ)) (hfₚ : ContDiff ℝ 1 (Function.uncurry fₚ))
    (hweak : ∀ φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ),
      (∫ t in Set.Ioi (0 : ℝ),
          (∫ x in Set.Iio (Φ t),
            uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x) +
          (∫ x in Set.Ioi (Φ t),
            uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x)) +
        (∫ t in Set.Ioi (0 : ℝ), a t * tangentialDeriv Φ φ t) +
        (∫ x : ℝ, u₀ x * φ (0, x)) +
        a 0 * φ (0, 0) = 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt a
      (-(fₚ t₀ (Φ t₀) - fₘ t₀ (Φ t₀)) + (uₚ t₀ (Φ t₀) - uₘ t₀ (Φ t₀)) * deriv Φ t₀) t₀ := by
  have hpdeₘ : ∀ t > 0, ∀ x < Φ t, deriv (fun s ↦ uₘ s x) t + deriv (fun y ↦ fₘ t y) x = 0 :=
    fun _ ht _ hx ↦ interior_conservationLaw_left_of_weak hΦ.continuous huₘ hfₘ hweak ht hx
  have hpdeₚ : ∀ t > 0, ∀ x > Φ t, deriv (fun s ↦ uₚ s x) t + deriv (fun y ↦ fₚ t y) x = 0 :=
    fun _ ht _ hx ↦ interior_conservationLaw_right_of_weak hΦ.continuous huₚ hfₚ hweak ht hx
  suffices hval :
      deriv a t₀ =
        -(fₚ t₀ (Φ t₀) - fₘ t₀ (Φ t₀)) + (uₚ t₀ (Φ t₀) - uₘ t₀ (Φ t₀)) * deriv Φ t₀ by
    rw [← hval]
    exact (ha.differentiable one_ne_zero).differentiableAt.hasDerivAt
  set D : ℝ → ℝ := fun t ↦
    deriv a t - (-(fₚ t (Φ t) - fₘ t (Φ t)) + (uₚ t (Φ t) - uₘ t (Φ t)) * deriv Φ t)
  have hΦ_cont : Continuous Φ := hΦ.continuous
  have hdΦ_cont : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
  have hda_cont : Continuous (deriv a) := ha.continuous_deriv le_rfl
  have hcurve : Continuous (fun t ↦ (t, Φ t)) := continuous_id.prodMk hΦ_cont
  have hD_cont : Continuous D :=
    hda_cont.sub ((((hfₚ.continuous.comp hcurve).sub (hfₘ.continuous.comp hcurve)).neg).add
      (((huₚ.continuous.comp hcurve).sub (huₘ.continuous.comp hcurve)).mul hdΦ_cont))
  by_contra hne
  have hpos_or_neg : 0 < D t₀ ∨ 0 < -D t₀ := by
    rcases lt_trichotomy (D t₀) 0 with hlt | heq | hgt
    · exact Or.inr (neg_pos.mpr hlt)
    · exact False.elim (hne (sub_eq_zero.mp heq))
    · exact Or.inl hgt
  obtain ⟨δ, hδ_pos, hδ_lt_t₀, hD_sign⟩ :
      ∃ δ > 0, δ < t₀ ∧
        ((∀ t ∈ Icc (t₀ - δ) (t₀ + δ), 0 < D t) ∨
         (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), 0 < -D t)) := by
    rcases hpos_or_neg with hpos | hneg
    · obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hD_cont.continuousAt (D t₀ / 2)
        (half_pos hpos)
      refine ⟨min (η / 2) (t₀ / 2), lt_min (half_pos hη_pos) (half_pos ht₀),
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self ht₀), Or.inl fun t ht ↦ ?_⟩
      have hdist : dist t t₀ < η := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        have := ht.1; have := ht.2; have : min (η / 2) (t₀ / 2) ≤ η / 2 := min_le_left _ _
        exact ⟨by linarith, by linarith⟩
      have hdiff := hη hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
      linarith
    · obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hD_cont.neg.continuousAt (-D t₀ / 2)
        (half_pos hneg)
      refine ⟨min (η / 2) (t₀ / 2), lt_min (half_pos hη_pos) (half_pos ht₀),
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self ht₀), Or.inr fun t ht ↦ ?_⟩
      have hdist : dist t t₀ < η := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        have := ht.1; have := ht.2; have : min (η / 2) (t₀ / 2) ≤ η / 2 := min_le_left _ _
        exact ⟨by linarith, by linarith⟩
      have hdiff := hη hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
      simp only [Pi.neg_apply] at hdiff
      linarith
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := t₀ - δ) (b := t₀ + δ)).exists_bound_of_continuousOn
    hΦ_cont.continuousOn
  set R : ℝ := max M 0 + 2
  have hΦ_bound : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |Φ t| ≤ R - 2 := by
    intro t ht
    have h1 : ‖Φ t‖ ≤ M := hM t ht
    rw [Real.norm_eq_abs] at h1
    have h2 : M ≤ max M 0 := le_max_left M 0
    dsimp [R]; linarith
  have hΦ_in_R : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), Φ t ∈ Icc (-R) R := by
    intro t ht
    have h1 := abs_le.mp (hΦ_bound t ht)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hR_pos : 0 < R + 1 := by linarith [le_max_right M 0]
  have hR_lt : R + 1 < R + 2 := by linarith
  let χ : ℝ → ℝ := bumpCutoff t₀ (δ / 2) δ (half_pos hδ_pos) (half_lt_self hδ_pos)
  let ψ : ℝ → ℝ := bumpCutoff 0 (R + 1) (R + 2) hR_pos hR_lt
  let φ : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * ψ p.2
  have hχc : ContDiff ℝ 1 χ := bumpCutoff_contDiff_one _ _
  have hψc : ContDiff ℝ 1 ψ := bumpCutoff_contDiff_one _ _
  let φ_test : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) :=
    bumpProductTestFunction t₀ (δ / 2) δ (half_pos hδ_pos) (half_lt_self hδ_pos)
      0 (R + 1) (R + 2) hR_pos hR_lt
  have hφ_cd : ContDiff ℝ 1 φ := φ_test.contDiff.of_le (mod_cast le_top)
  have hχ_zero_outside : ∀ t : ℝ, δ ≤ |t - t₀| → χ t = 0 :=
    fun t ht ↦ bumpCutoff_eq_zero _ _ ht
  have hdχ_zero_outside : ∀ t : ℝ, t ∉ Ioo (t₀ - δ) (t₀ + δ) → deriv χ t = 0 := by
    intro t ht
    have hnot : t ≤ t₀ - δ ∨ t₀ + δ ≤ t := by
      by_cases h1 : t ≤ t₀ - δ
      · exact Or.inl h1
      · push Not at h1
        exact Or.inr (le_of_not_gt fun hlt ↦ ht ⟨h1, hlt⟩)
    rcases hnot with hle | hge
    · exact deriv_eq_zero_of_Iic hχc
        (fun y hy ↦ hχ_zero_outside y (le_trans (by linarith) (neg_le_abs (y - t₀)))) hle
    · exact deriv_eq_zero_of_Ici hχc
        (fun y hy ↦ hχ_zero_outside y (le_trans (by linarith) (le_abs_self (y - t₀)))) hge
  have hψ_one_on : ∀ x ∈ Icc (-R) R, ψ x = 1 := fun x hx ↦
    bumpCutoff_eq_one _ _ (by rw [sub_zero, abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hψ_zero_outside : ∀ x : ℝ, R + 2 ≤ |x| → ψ x = 0 := fun x hx ↦
    bumpCutoff_eq_zero _ _ (by simpa [sub_zero] using hx)
  have hdψ_zero_on : ∀ x ∈ Icc (-R) R, deriv ψ x = 0 := by
    intro x hx
    have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show -R - 1 < x by linarith [hx.1])
        (show x < R + 1 by linarith [hx.2])] with y hy
      exact bumpCutoff_eq_one _ _
        (by rw [sub_zero, abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    simpa using hev.deriv_eq
  have hχ0 : χ 0 = 0 :=
    hχ_zero_outside 0 (by rw [zero_sub, abs_neg, abs_of_pos ht₀]; linarith)
  have hφ0_x : ∀ x : ℝ, φ (0, x) = 0 := fun x ↦ by simp [φ, hχ0]
  have hIio_reduce : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      (∫ x in Set.Iio (Φ t),
        uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x) =
      ∫ x in (-R - 2)..(Φ t),
        uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x := by
    intro t ht
    refine integral_Iio_eq_intervalIntegral (by linarith [(hΦ_in_R t ht).1]) fun x hx ↦ ?_
    have hψx : ψ x = 0 := hψ_zero_outside x (le_trans (by linarith) (neg_le_abs x))
    have hdψx : deriv ψ x = 0 := deriv_eq_zero_of_Iic hψc
      (fun y hy ↦ hψ_zero_outside y (le_trans (by linarith) (neg_le_abs y))) hx
    simp [φ, deriv_product_space hψc, hψx, hdψx]
  have hIoi_reduce : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      (∫ x in Set.Ioi (Φ t),
        uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x) =
      ∫ x in (Φ t)..(R + 2),
        uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x := by
    intro t ht
    refine integral_Ioi_eq_intervalIntegral (by linarith [(hΦ_in_R t ht).2]) fun x hx ↦ ?_
    have hψx : ψ x = 0 := hψ_zero_outside x (le_trans (by linarith) (le_abs_self x))
    have hdψx : deriv ψ x = 0 := deriv_eq_zero_of_Ici hψc
      (fun y hy ↦ hψ_zero_outside y (le_trans (by linarith) (le_abs_self y))) hx
    simp [φ, deriv_product_space hψc, hψx, hdψx]
  have htan_reduce : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), tangentialDeriv Φ φ t = deriv χ t := by
    intro t ht
    have hΦt_mem := hΦ_in_R t ht
    rw [tangentialDeriv_eq hφ_cd ((hΦ.differentiable one_ne_zero).differentiableAt)]
    simp [φ, deriv_product_space hψc, hψ_one_on (Φ t) hΦt_mem, hdψ_zero_on (Φ t) hΦt_mem]
  have hint_t_eq :
      (∫ t in Set.Ioi (0 : ℝ),
          (∫ x in Set.Iio (Φ t),
            uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x) +
          (∫ x in Set.Ioi (Φ t),
            uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x)) +
        (∫ t in Set.Ioi (0 : ℝ), a t * tangentialDeriv Φ φ t) =
      ∫ t in (t₀ - δ)..(t₀ + δ),
        ((∫ x in (-R - 2)..(Φ t),
            uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x) +
          (∫ x in (Φ t)..(R + 2),
            uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x) +
          a t * deriv χ t) := by
    set G₁ : ℝ → ℝ := fun t ↦
      (∫ x in Set.Iio (Φ t),
        uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x) +
      (∫ x in Set.Ioi (Φ t),
        uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x)
    set G₂ : ℝ → ℝ := fun t ↦ a t * tangentialDeriv Φ φ t
    have hχ_out : ∀ t : ℝ, t ∉ Ioo (t₀ - δ) (t₀ + δ) → χ t = 0 := by
      intro t ht
      apply hχ_zero_outside
      by_contra hlt; rw [not_le, abs_lt] at hlt
      exact ht ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
    have hcont_left : ContinuousOn
        (fun t ↦ ∫ x in (-R - 2)..(Φ t),
          uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x)
        (Icc (t₀ - δ) (t₀ + δ)) := by
      refine intervalIntegral.continuousOn_integral_upper_of_continuousOn
        (A := -R - 2) (B := R + 2) ?_
        ⟨le_rfl, by linarith [le_max_right M 0]⟩ hΦ_cont.continuousOn fun t ht ↦
        ⟨by linarith [(hΦ_in_R t ht).1], by linarith [(hΦ_in_R t ht).2]⟩
      exact (((huₘ.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
        ((continuous_partial_time (u := Function.curry φ) hφ_cd).comp
          (continuous_snd.prodMk continuous_fst))).add
        ((hfₘ.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
          ((continuous_partial_space (u := Function.curry φ) hφ_cd).comp
            (continuous_snd.prodMk continuous_fst)))).continuousOn
    have hcont_right : ContinuousOn
        (fun t ↦ ∫ x in (Φ t)..(R + 2),
          uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x)
        (Icc (t₀ - δ) (t₀ + δ)) := by
      refine intervalIntegral.continuousOn_integral_of_continuousOn
        (A := -R - 2) (B := R + 2) ?_
        hΦ_cont.continuousOn continuousOn_const
        (fun t ht ↦ ⟨by linarith [(hΦ_in_R t ht).1], by linarith [(hΦ_in_R t ht).2]⟩)
        (fun _ _ ↦ ⟨by linarith [le_max_right M 0], le_rfl⟩)
      exact (((huₚ.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
        ((continuous_partial_time (u := Function.curry φ) hφ_cd).comp
          (continuous_snd.prodMk continuous_fst))).add
        ((hfₚ.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
          ((continuous_partial_space (u := Function.curry φ) hφ_cd).comp
            (continuous_snd.prodMk continuous_fst)))).continuousOn
    have hG₁_ii : IntervalIntegrable G₁ volume (t₀ - δ) (t₀ + δ) := by
      refine ((hcont_left.add hcont_right).intervalIntegrable_of_Icc (by linarith)).congr ?_
      intro t ht
      have ht' : t ∈ Icc (t₀ - δ) (t₀ + δ) :=
        Ioc_subset_Icc_self (by rwa [uIoc_of_le (by linarith)] at ht)
      simp [G₁, hIio_reduce t ht', hIoi_reduce t ht']
    have hG₂_ii : IntervalIntegrable G₂ volume (t₀ - δ) (t₀ + δ) := by
      refine ((ha.continuous.mul
        (hχc.continuous_deriv le_rfl)).continuousOn.intervalIntegrable_of_Icc
        (by linarith)).congr ?_
      intro t ht
      have ht' : t ∈ Icc (t₀ - δ) (t₀ + δ) :=
        Ioc_subset_Icc_self (by rwa [uIoc_of_le (by linarith)] at ht)
      simp [G₂, htan_reduce t ht']
    have hG₁_zero_le : ∀ t : ℝ, t ≤ t₀ - δ → G₁ t = 0 := by
      intro t ht
      have hnot : t ∉ Ioo (t₀ - δ) (t₀ + δ) := fun h ↦ by linarith [h.1]
      dsimp [G₁, φ]
      simp [deriv_product_time hχc, hχ_out t hnot, hdχ_zero_outside t hnot]
    have hG₂_zero_le : ∀ t : ℝ, t ≤ t₀ - δ → G₂ t = 0 := by
      intro t ht
      have hnot : t ∉ Ioo (t₀ - δ) (t₀ + δ) := fun h ↦ by linarith [h.1]
      dsimp [G₂]
      rw [tangentialDeriv_eq hφ_cd ((hΦ.differentiable one_ne_zero).differentiableAt)]
      simp [φ, deriv_product_time hχc, hχ_out t hnot, hdχ_zero_outside t hnot]
    have hIoi₁ : ∫ t in Set.Ioi (0 : ℝ), G₁ t = ∫ t in (t₀ - δ)..(t₀ + δ), G₁ t := by
      have h1 : ∫ t in Set.Ioi (0 : ℝ), G₁ t = ∫ t in (0 : ℝ)..(t₀ + δ), G₁ t := by
        refine integral_Ioi_eq_intervalIntegral (a := 0) (b := t₀ + δ) (by linarith) fun t ht ↦ ?_
        have hnot : t ∉ Ioo (t₀ - δ) (t₀ + δ) := fun h ↦ by linarith [h.2]
        dsimp [G₁, φ]
        simp [deriv_product_time hχc, hχ_out t hnot, hdχ_zero_outside t hnot]
      have h0_ii : IntervalIntegrable G₁ volume 0 (t₀ - δ) :=
        (intervalIntegrable_const (c := 0)).congr fun t ht ↦ by
          rw [uIoc_of_le (by linarith)] at ht
          exact (hG₁_zero_le t ht.2).symm
      have h0_eq : ∫ t in (0 : ℝ)..(t₀ - δ), G₁ t = 0 := by
        have h := intervalIntegral.integral_congr (μ := MeasureTheory.volume)
          (a := (0 : ℝ)) (b := t₀ - δ)
          (f := G₁) (g := fun _ ↦ (0 : ℝ)) (by
            rw [uIcc_of_le (by linarith)]
            exact fun t ht ↦ hG₁_zero_le t ht.2)
        simpa using h
      rw [h1, ← intervalIntegral.integral_add_adjacent_intervals h0_ii hG₁_ii, h0_eq, zero_add]
    have hIoi₂ : ∫ t in Set.Ioi (0 : ℝ), G₂ t = ∫ t in (t₀ - δ)..(t₀ + δ), G₂ t := by
      have h1 : ∫ t in Set.Ioi (0 : ℝ), G₂ t = ∫ t in (0 : ℝ)..(t₀ + δ), G₂ t := by
        refine integral_Ioi_eq_intervalIntegral (a := 0) (b := t₀ + δ) (by linarith) fun t ht ↦ ?_
        have hnot : t ∉ Ioo (t₀ - δ) (t₀ + δ) := fun h ↦ by linarith [h.2]
        dsimp [G₂]
        rw [tangentialDeriv_eq hφ_cd ((hΦ.differentiable one_ne_zero).differentiableAt)]
        simp [φ, deriv_product_time hχc, hχ_out t hnot, hdχ_zero_outside t hnot]
      have h0_ii : IntervalIntegrable G₂ volume 0 (t₀ - δ) :=
        (intervalIntegrable_const (c := 0)).congr fun t ht ↦ by
          rw [uIoc_of_le (by linarith)] at ht
          exact (hG₂_zero_le t ht.2).symm
      have h0_eq : ∫ t in (0 : ℝ)..(t₀ - δ), G₂ t = 0 := by
        have h := intervalIntegral.integral_congr (μ := MeasureTheory.volume)
          (a := (0 : ℝ)) (b := t₀ - δ)
          (f := G₂) (g := fun _ ↦ (0 : ℝ)) (by
            rw [uIcc_of_le (by linarith)]
            exact fun t ht ↦ hG₂_zero_le t ht.2)
        simpa using h
      rw [h1, ← intervalIntegral.integral_add_adjacent_intervals h0_ii hG₂_ii, h0_eq, zero_add]
    rw [hIoi₁, hIoi₂, ← intervalIntegral.integral_add hG₁_ii hG₂_ii]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (by linarith)]
    intro t ht
    simp [G₁, G₂, hIio_reduce t ht, hIoi_reduce t ht, htan_reduce t ht]
  set Bₘ : ℝ → ℝ := fun t ↦ ∫ x in (-R - 2)..(Φ t), uₘ t x * χ t * ψ x
  set Bₚ : ℝ → ℝ := fun t ↦ ∫ x in (Φ t)..(R + 2), uₚ t x * χ t * ψ x
  have hΦ_nhds : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ᶠ s in 𝓝 t, Φ s ∈ Icc (-R - 2) (R + 2) := by
    intro t ht
    filter_upwards [hΦ_cont.continuousAt (Ioo_mem_nhds (a := -R - 2) (b := R + 2)
      (by linarith [(hΦ_in_R t ht).1]) (by linarith [(hΦ_in_R t ht).2]))] with s hs
    exact Ioo_subset_Icc_self hs
  have hBₘ_deriv : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt Bₘ
        (uₘ t (Φ t) * χ t * deriv Φ t +
          ∫ x in (-R - 2)..(Φ t),
            (deriv (fun s ↦ uₘ s x) t * χ t * ψ x + uₘ t x * deriv χ t * ψ x)) t := by
    intro t ht
    simpa [hψ_one_on (Φ t) (hΦ_in_R t ht)] using
      moving_upper_integral_hasDerivAt hδ_pos huₘ hχc hψc hΦ
        ⟨le_rfl, by linarith [le_max_right M 0]⟩ (hΦ_nhds t ht)
  have hBₚ_deriv : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt Bₚ
        (-uₚ t (Φ t) * χ t * deriv Φ t +
          ∫ x in (Φ t)..(R + 2),
            (deriv (fun s ↦ uₚ s x) t * χ t * ψ x + uₚ t x * deriv χ t * ψ x)) t := by
    intro t ht
    simpa [hψ_one_on (Φ t) (hΦ_in_R t ht)] using
      moving_lower_integral_hasDerivAt hδ_pos huₚ hχc hψc hΦ
        ⟨by linarith [le_max_right M 0], le_rfl⟩ (hΦ_nhds t ht)
  have hB_tot_deriv : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun s ↦ Bₘ s + Bₚ s + a s * χ s)
        ((uₘ t (Φ t) * χ t * deriv Φ t +
            ∫ x in (-R - 2)..(Φ t),
              (deriv (fun s ↦ uₘ s x) t * χ t * ψ x + uₘ t x * deriv χ t * ψ x)) +
          (-uₚ t (Φ t) * χ t * deriv Φ t +
            ∫ x in (Φ t)..(R + 2),
              (deriv (fun s ↦ uₚ s x) t * χ t * ψ x + uₚ t x * deriv χ t * ψ x)) +
          (deriv a t * χ t + a t * deriv χ t)) t := by
    intro t ht
    exact ((hBₘ_deriv t ht).add (hBₚ_deriv t ht)).add
      (((ha.differentiable one_ne_zero).differentiableAt.hasDerivAt).mul
        ((hχc.differentiable one_ne_zero).differentiableAt.hasDerivAt))
  have hpointwise : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      ((∫ x in (-R - 2)..(Φ t),
          uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x) +
        (∫ x in (Φ t)..(R + 2),
          uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x) +
        a t * deriv χ t) =
      deriv (fun s ↦ Bₘ s + Bₚ s + a s * χ s) t - D t * χ t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hΦt_mem := hΦ_in_R t ht
    rw [(hB_tot_deriv t ht).deriv]
    have hspₘ :
        (∫ x in (-R - 2)..(Φ t),
          (deriv (fun y ↦ fₘ t y) x * χ t * ψ x + fₘ t x * χ t * deriv ψ x)) =
        fₘ t (Φ t) * χ t := by
      have hf1 : ContDiff ℝ 1 (fun y ↦ fₘ t y) := hfₘ.comp (contDiff_const.prodMk contDiff_id)
      rw [spatial_flux_ftc hf1 hψc, hψ_one_on (Φ t) hΦt_mem,
        hψ_zero_outside (-R - 2) (by rw [abs_of_nonpos (by linarith [le_max_right M 0])]; linarith)]
      ring
    have hspₚ :
        (∫ x in (Φ t)..(R + 2),
          (deriv (fun y ↦ fₚ t y) x * χ t * ψ x + fₚ t x * χ t * deriv ψ x)) =
        -fₚ t (Φ t) * χ t := by
      have hf1 : ContDiff ℝ 1 (fun y ↦ fₚ t y) := hfₚ.comp (contDiff_const.prodMk contDiff_id)
      rw [spatial_flux_ftc hf1 hψc, hψ_one_on (Φ t) hΦt_mem,
        hψ_zero_outside (R + 2) (by rw [abs_of_nonneg (by linarith [le_max_right M 0])])]
      ring
    have hpdeₘ_int :
        (∫ x in (-R - 2)..(Φ t),
          (deriv (fun s ↦ uₘ s x) t * χ t * ψ x + uₘ t x * deriv χ t * ψ x)) +
        (∫ x in (-R - 2)..(Φ t),
          (deriv (fun y ↦ fₘ t y) x * χ t * ψ x + fₘ t x * χ t * deriv ψ x)) =
        ∫ x in (-R - 2)..(Φ t),
          (uₘ t x * deriv (fun s ↦ φ (s, x)) t + fₘ t x * deriv (fun y ↦ φ (t, y)) x) := by
      rw [← intervalIntegral.integral_add
        (f := fun x ↦ deriv (fun s ↦ uₘ s x) t * χ t * ψ x + uₘ t x * deriv χ t * ψ x)
        (g := fun x ↦ deriv (fun y ↦ fₘ t y) x * χ t * ψ x + fₘ t x * χ t * deriv ψ x)
        (Continuous.intervalIntegrable ((((continuous_partial_time huₘ).comp
          (continuous_const.prodMk continuous_id)).mul continuous_const |>.mul hψc.continuous).add
          ((huₘ.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const
            |>.mul hψc.continuous)) _ _)
        (Continuous.intervalIntegrable ((((continuous_partial_space hfₘ).comp
          (continuous_const.prodMk continuous_id)).mul continuous_const |>.mul hψc.continuous).add
          ((hfₘ.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const
            |>.mul (hψc.continuous_deriv le_rfl))) _ _)]
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [hΦt_mem.1]) fun x hx ↦ ?_
      have hp := hpdeₘ t ht_pos x hx.2
      simp only [φ, deriv_product_time hχc, deriv_product_space hψc]
      linear_combination (χ t * ψ x) * hp
    have hpdeₚ_int :
        (∫ x in (Φ t)..(R + 2),
          (deriv (fun s ↦ uₚ s x) t * χ t * ψ x + uₚ t x * deriv χ t * ψ x)) +
        (∫ x in (Φ t)..(R + 2),
          (deriv (fun y ↦ fₚ t y) x * χ t * ψ x + fₚ t x * χ t * deriv ψ x)) =
        ∫ x in (Φ t)..(R + 2),
          (uₚ t x * deriv (fun s ↦ φ (s, x)) t + fₚ t x * deriv (fun y ↦ φ (t, y)) x) := by
      rw [← intervalIntegral.integral_add
        (f := fun x ↦ deriv (fun s ↦ uₚ s x) t * χ t * ψ x + uₚ t x * deriv χ t * ψ x)
        (g := fun x ↦ deriv (fun y ↦ fₚ t y) x * χ t * ψ x + fₚ t x * χ t * deriv ψ x)
        (Continuous.intervalIntegrable ((((continuous_partial_time huₚ).comp
          (continuous_const.prodMk continuous_id)).mul continuous_const |>.mul hψc.continuous).add
          ((huₚ.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const
            |>.mul hψc.continuous)) _ _)
        (Continuous.intervalIntegrable ((((continuous_partial_space hfₚ).comp
          (continuous_const.prodMk continuous_id)).mul continuous_const |>.mul hψc.continuous).add
          ((hfₚ.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const
            |>.mul (hψc.continuous_deriv le_rfl))) _ _)]
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [hΦt_mem.2]) fun x hx ↦ ?_
      have hp := hpdeₚ t ht_pos x hx.1
      simp only [φ, deriv_product_time hχc, deriv_product_space hψc]
      linear_combination (χ t * ψ x) * hp
    dsimp [D]
    linarith
  have hweak_φ := hweak φ_test
  have hφ_coe : (φ_test : ℝ × ℝ → ℝ) = φ := rfl
  simp only [hφ_coe, hφ0_x, mul_zero, MeasureTheory.integral_zero, add_zero] at hweak_φ
  rw [hint_t_eq, intervalIntegral.integral_congr (by
    rw [uIcc_of_le (by linarith)]; exact hpointwise)] at hweak_φ
  have hdB_cont : ContinuousOn (deriv (fun s ↦ Bₘ s + Bₚ s + a s * χ s))
      (Icc (t₀ - δ) (t₀ + δ)) := by
    have heq : EqOn (deriv (fun s ↦ Bₘ s + Bₚ s + a s * χ s))
        (fun t ↦
          (uₘ t (Φ t) * χ t * deriv Φ t +
            ∫ x in (-R - 2)..(Φ t),
              (deriv (fun s ↦ uₘ s x) t * χ t * ψ x + uₘ t x * deriv χ t * ψ x)) +
          (-uₚ t (Φ t) * χ t * deriv Φ t +
            ∫ x in (Φ t)..(R + 2),
              (deriv (fun s ↦ uₚ s x) t * χ t * ψ x + uₚ t x * deriv χ t * ψ x)) +
          (deriv a t * χ t + a t * deriv χ t)) (Icc (t₀ - δ) (t₀ + δ)) :=
      fun t ht ↦ (hB_tot_deriv t ht).deriv
    refine ContinuousOn.congr ?_ heq
    have hc1 : ContinuousOn
        (fun t ↦ ∫ x in (-R - 2)..(Φ t),
          (deriv (fun s ↦ uₘ s x) t * χ t * ψ x + uₘ t x * deriv χ t * ψ x))
        (Icc (t₀ - δ) (t₀ + δ)) := by
      refine intervalIntegral.continuousOn_integral_upper_of_continuousOn
        (A := -R - 2) (B := R + 2) ?_
        ⟨le_rfl, by linarith [le_max_right M 0]⟩ hΦ_cont.continuousOn fun t ht ↦
        ⟨by linarith [(hΦ_in_R t ht).1], by linarith [(hΦ_in_R t ht).2]⟩
      exact ((((continuous_partial_time huₘ).comp (continuous_snd.prodMk continuous_fst)).mul
        (hχc.continuous.comp continuous_snd) |>.mul (hψc.continuous.comp continuous_fst)).add
        (((huₘ.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
          ((hχc.continuous_deriv le_rfl).comp continuous_snd)).mul
            (hψc.continuous.comp continuous_fst))).continuousOn
    have hc2 : ContinuousOn
        (fun t ↦ ∫ x in (Φ t)..(R + 2),
          (deriv (fun s ↦ uₚ s x) t * χ t * ψ x + uₚ t x * deriv χ t * ψ x))
        (Icc (t₀ - δ) (t₀ + δ)) := by
      refine intervalIntegral.continuousOn_integral_of_continuousOn
        (A := -R - 2) (B := R + 2) ?_
        hΦ_cont.continuousOn continuousOn_const
        (fun t ht ↦ ⟨by linarith [(hΦ_in_R t ht).1], by linarith [(hΦ_in_R t ht).2]⟩)
        (fun _ _ ↦ ⟨by linarith [le_max_right M 0], le_rfl⟩)
      exact ((((continuous_partial_time huₚ).comp (continuous_snd.prodMk continuous_fst)).mul
        (hχc.continuous.comp continuous_snd) |>.mul (hψc.continuous.comp continuous_fst)).add
        (((huₚ.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
          ((hχc.continuous_deriv le_rfl).comp continuous_snd)).mul
            (hψc.continuous.comp continuous_fst))).continuousOn
    exact (((((huₘ.continuous.comp hcurve).mul hχc.continuous).mul hdΦ_cont).continuousOn.add
      hc1).add
      (((((huₚ.continuous.comp hcurve).neg.mul hχc.continuous).mul hdΦ_cont).continuousOn).add
        hc2)).add
      ((hda_cont.mul hχc.continuous).add
        (ha.continuous.mul (hχc.continuous_deriv le_rfl))).continuousOn
  have hdB_rhs_cont : ContinuousOn
      (fun t ↦
        (uₘ t (Φ t) * χ t * deriv Φ t +
          ∫ x in (-R - 2)..(Φ t),
            (deriv (fun s ↦ uₘ s x) t * χ t * ψ x + uₘ t x * deriv χ t * ψ x)) +
        (-uₚ t (Φ t) * χ t * deriv Φ t +
          ∫ x in (Φ t)..(R + 2),
            (deriv (fun s ↦ uₚ s x) t * χ t * ψ x + uₚ t x * deriv χ t * ψ x)) +
        (deriv a t * χ t + a t * deriv χ t))
      (Icc (t₀ - δ) (t₀ + δ)) := by
    have heq : EqOn
        (fun t ↦
          (uₘ t (Φ t) * χ t * deriv Φ t +
            ∫ x in (-R - 2)..(Φ t),
              (deriv (fun s ↦ uₘ s x) t * χ t * ψ x + uₘ t x * deriv χ t * ψ x)) +
          (-uₚ t (Φ t) * χ t * deriv Φ t +
            ∫ x in (Φ t)..(R + 2),
              (deriv (fun s ↦ uₚ s x) t * χ t * ψ x + uₚ t x * deriv χ t * ψ x)) +
          (deriv a t * χ t + a t * deriv χ t))
        (deriv (fun s ↦ Bₘ s + Bₚ s + a s * χ s)) (Icc (t₀ - δ) (t₀ + δ)) :=
      fun t ht ↦ (hB_tot_deriv t ht).deriv.symm
    exact hdB_cont.congr heq
  have hftc_t :
      ∫ t in (t₀ - δ)..(t₀ + δ), deriv (fun s ↦ Bₘ s + Bₚ s + a s * χ s) t = 0 := by
    have hcongr :
        (∫ t in (t₀ - δ)..(t₀ + δ), deriv (fun s ↦ Bₘ s + Bₚ s + a s * χ s) t) =
        ∫ t in (t₀ - δ)..(t₀ + δ),
          ((uₘ t (Φ t) * χ t * deriv Φ t +
            ∫ x in (-R - 2)..(Φ t),
              (deriv (fun s ↦ uₘ s x) t * χ t * ψ x + uₘ t x * deriv χ t * ψ x)) +
          (-uₚ t (Φ t) * χ t * deriv Φ t +
            ∫ x in (Φ t)..(R + 2),
              (deriv (fun s ↦ uₚ s x) t * χ t * ψ x + uₚ t x * deriv χ t * ψ x)) +
          (deriv a t * χ t + a t * deriv χ t)) := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le (by linarith)]
      intro t ht
      exact (hB_tot_deriv t ht).deriv
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ Bₘ s + Bₚ s + a s * χ s)
      (fun t ht ↦ hB_tot_deriv t (by rwa [uIcc_of_le (by linarith)] at ht))
      (hdB_rhs_cont.intervalIntegrable_of_Icc (by linarith))]
    have hχ_lo : χ (t₀ - δ) = 0 := hχ_zero_outside (t₀ - δ) (by simp [abs_of_pos hδ_pos])
    have hχ_hi : χ (t₀ + δ) = 0 := hχ_zero_outside (t₀ + δ) (by simp [abs_of_pos hδ_pos])
    simp [Bₘ, Bₚ, hχ_lo, hχ_hi]
  rw [intervalIntegral.integral_sub
    (f := deriv (fun s ↦ Bₘ s + Bₚ s + a s * χ s)) (g := fun t ↦ D t * χ t)
    (hdB_cont.intervalIntegrable_of_Icc (by linarith))
    ((hD_cont.mul hχc.continuous).continuousOn.intervalIntegrable_of_Icc (by linarith)),
    hftc_t, zero_sub, neg_eq_zero] at hweak_φ
  have hχ_t₀ : χ t₀ = 1 := bumpCutoff_eq_one _ _ (by simp [le_of_lt (half_pos hδ_pos)])
  rcases hD_sign with hD_pos | hD_neg
  · have hpos_int : 0 < ∫ t in (t₀ - δ)..(t₀ + δ), D t * χ t := by
      simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (f := fun _ ↦ (0 : ℝ)) (g := fun t ↦ D t * χ t)
        (by linarith) continuousOn_const (hD_cont.mul hχc.continuous).continuousOn
        (fun t ht ↦ mul_nonneg (hD_pos t (Ioc_subset_Icc_self ht)).le (bumpCutoff_nonneg _ _ t))
        ⟨t₀, ⟨by linarith, by linarith⟩, by
          simp only [hχ_t₀, mul_one]; exact hD_pos t₀ ⟨by linarith, by linarith⟩⟩
    linarith
  · have hpos_int : 0 < ∫ t in (t₀ - δ)..(t₀ + δ), (-D t) * χ t := by
      simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (f := fun _ ↦ (0 : ℝ)) (g := fun t ↦ (-D t) * χ t)
        (by linarith) continuousOn_const (hD_cont.neg.mul hχc.continuous).continuousOn
        (fun t ht ↦ mul_nonneg (hD_neg t (Ioc_subset_Icc_self ht)).le (bumpCutoff_nonneg _ _ t))
        ⟨t₀, ⟨by linarith, by linarith⟩, by
          simp only [hχ_t₀, mul_one]; exact hD_neg t₀ ⟨by linarith, by linarith⟩⟩
    have hneg_int : ∫ t in (t₀ - δ)..(t₀ + δ), (-D t) * χ t = 0 := by
      have : (fun t ↦ (-D t) * χ t) = fun t ↦ -(D t * χ t) := by ext t; ring
      rw [this, intervalIntegral.integral_neg, hweak_φ, neg_zero]
    linarith

/-- Any generalized strongly singular solution `P` with piecewise `C^1` side fields satisfies the
classical conservative mass and total energy equations pointwise on the smooth bulk regions
`{x < Φ(t)}` and `{x > Φ(t)}` for all `t > 0`. -/
theorem interiorConservativePDEs_of_isGeneralizedSingularSol
    {P : SingularShockProfile}
    (hsol : IsGeneralizedSingularSol P)
    (hreg : IsPiecewiseC1Sides P) :
    (∀ t > 0, ∀ x < P.Φ t,
      deriv (fun s ↦ P.ρₘ s x) t + deriv (fun y ↦ P.ρₘ t y * P.Vₘ t y) x = 0 ∧
      deriv (fun s ↦ (P.ρₘ s x * P.Vₘ s x ^ 2 + P.Eₘ s x ^ 2) / 2) t +
        deriv (fun y ↦ P.ρₘ t y * P.Vₘ t y ^ 3 / 2) x = 0) ∧
    (∀ t > 0, ∀ x > P.Φ t,
      deriv (fun s ↦ P.ρₚ s x) t + deriv (fun y ↦ P.ρₚ t y * P.Vₚ t y) x = 0 ∧
      deriv (fun s ↦ (P.ρₚ s x * P.Vₚ s x ^ 2 + P.Eₚ s x ^ 2) / 2) t +
        deriv (fun y ↦ P.ρₚ t y * P.Vₚ t y ^ 3 / 2) x = 0) := by
  rw [isGeneralizedSingularSol_def] at hsol
  rw [isPiecewiseC1Sides_def] at hreg
  obtain ⟨_, hΦ1, _, hweak⟩ := hsol
  obtain ⟨hVₘ, hVₚ, hEₘ, hEₚ, hρₘ, hρₚ⟩ := hreg
  have hweak_mass : ∀ φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ),
      (∫ t in Set.Ioi (0 : ℝ),
          (∫ x in Set.Iio (P.Φ t),
            P.ρₘ t x * deriv (fun s ↦ φ (s, x)) t +
              (P.ρₘ t x * P.Vₘ t x) * deriv (fun y ↦ φ (t, y)) x) +
          (∫ x in Set.Ioi (P.Φ t),
            P.ρₚ t x * deriv (fun s ↦ φ (s, x)) t +
              (P.ρₚ t x * P.Vₚ t x) * deriv (fun y ↦ φ (t, y)) x)) +
        (∫ t in Set.Ioi (0 : ℝ), P.e t * tangentialDeriv P.Φ φ t) +
        (∫ x : ℝ, P.ρ₀ x * φ (0, x)) +
        P.e 0 * φ (0, 0) = 0 := fun φ ↦ by
    have h1 := (hweak φ).1
    simp only [mul_add, ← mul_assoc] at h1
    exact h1
  have hfₘ_mass : ContDiff ℝ 1 (Function.uncurry fun s x ↦ P.ρₘ s x * P.Vₘ s x) := hρₘ.mul hVₘ
  have hfₚ_mass : ContDiff ℝ 1 (Function.uncurry fun s x ↦ P.ρₚ s x * P.Vₚ s x) := hρₚ.mul hVₚ
  have huₘ_en : ContDiff ℝ 1
      (Function.uncurry fun s x ↦ (P.ρₘ s x * P.Vₘ s x ^ 2 + P.Eₘ s x ^ 2) / 2) :=
    ((hρₘ.mul (hVₘ.pow 2)).add (hEₘ.pow 2)).div_const 2
  have huₚ_en : ContDiff ℝ 1
      (Function.uncurry fun s x ↦ (P.ρₚ s x * P.Vₚ s x ^ 2 + P.Eₚ s x ^ 2) / 2) :=
    ((hρₚ.mul (hVₚ.pow 2)).add (hEₚ.pow 2)).div_const 2
  have hfₘ_en : ContDiff ℝ 1
      (Function.uncurry fun s x ↦ P.ρₘ s x * P.Vₘ s x ^ 3 / 2) :=
    (hρₘ.mul (hVₘ.pow 3)).div_const 2
  have hfₚ_en : ContDiff ℝ 1
      (Function.uncurry fun s x ↦ P.ρₚ s x * P.Vₚ s x ^ 3 / 2) :=
    (hρₚ.mul (hVₚ.pow 3)).div_const 2
  exact ⟨fun t ht x hx ↦
      ⟨interior_conservationLaw_left_of_weak hΦ1.continuous hρₘ hfₘ_mass hweak_mass ht hx,
       interior_conservationLaw_left_of_weak hΦ1.continuous huₘ_en hfₘ_en
         (fun φ ↦ (hweak φ).2) ht hx⟩,
    fun t ht x hx ↦
      ⟨interior_conservationLaw_right_of_weak hΦ1.continuous hρₚ hfₚ_mass hweak_mass ht hx,
       interior_conservationLaw_right_of_weak hΦ1.continuous huₚ_en hfₚ_en
         (fun φ ↦ (hweak φ).2) ht hx⟩⟩

/-- Every generalized strongly singular solution `P` with piecewise `C^1` side fields, `C^2`
interface `Φ`, and `C^1` singular mass amplitude `e` satisfies the generalized Rankine–Hugoniot
ordinary differential equations along `x = Φ(t)` for all `t > 0`:
1. `e'(t) = -[\hat{ρ} V]|_{x=Φ(t)} + [\hat{ρ}]|_{x=Φ(t)} Φ'(t)`,
2. `(d/dt)(e(t) (Φ'(t))^2 / 2) = -[\hat{ρ} V^3 / 2]|_{x=Φ(t)} +
   [(\hat{ρ} V^2 + E^2) / 2]|_{x=Φ(t)} Φ'(t)`. -/
theorem generalizedRankineHugoniot_of_isGeneralizedSingularSol
    {P : SingularShockProfile}
    (hsol : IsGeneralizedSingularSol P)
    (hΦ : ContDiff ℝ 2 P.Φ)
    (he : ContDiff ℝ 1 P.e)
    (hreg : IsPiecewiseC1Sides P)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt P.e
      (-(P.ρₚ t (P.Φ t) * P.Vₚ t (P.Φ t) - P.ρₘ t (P.Φ t) * P.Vₘ t (P.Φ t)) +
        (P.ρₚ t (P.Φ t) - P.ρₘ t (P.Φ t)) * deriv P.Φ t) t ∧
    HasDerivAt (fun s ↦ P.e s * deriv P.Φ s ^ 2 / 2)
      (-((P.ρₚ t (P.Φ t) * P.Vₚ t (P.Φ t) ^ 3 / 2) -
          (P.ρₘ t (P.Φ t) * P.Vₘ t (P.Φ t) ^ 3 / 2)) +
        (((P.ρₚ t (P.Φ t) * P.Vₚ t (P.Φ t) ^ 2 + P.Eₚ t (P.Φ t) ^ 2) / 2) -
          ((P.ρₘ t (P.Φ t) * P.Vₘ t (P.Φ t) ^ 2 + P.Eₘ t (P.Φ t) ^ 2) / 2)) *
        deriv P.Φ t) t := by
  rw [isGeneralizedSingularSol_def] at hsol
  rw [isPiecewiseC1Sides_def] at hreg
  obtain ⟨_, hΦ1, _, hweak⟩ := hsol
  obtain ⟨hVₘ, hVₚ, hEₘ, hEₚ, hρₘ, hρₚ⟩ := hreg
  refine ⟨?_, ?_⟩
  · have hfₘ_mass : ContDiff ℝ 1 (Function.uncurry fun s x ↦ P.ρₘ s x * P.Vₘ s x) :=
      hρₘ.mul hVₘ
    have hfₚ_mass : ContDiff ℝ 1 (Function.uncurry fun s x ↦ P.ρₚ s x * P.Vₚ s x) :=
      hρₚ.mul hVₚ
    exact generalizedRH_conservationLaw (u₀ := P.ρ₀) hΦ1 he hρₘ hρₚ hfₘ_mass hfₚ_mass
      (fun φ ↦ by
        have h1 := (hweak φ).1
        simp only [mul_add, ← mul_assoc] at h1
        exact h1) ht
  · have ha_energy : ContDiff ℝ 1 (fun s ↦ P.e s * deriv P.Φ s ^ 2 / 2) :=
      (he.mul ((ContDiff.deriv' (n := 1) hΦ).pow 2)).div_const 2
    have huₘ_en : ContDiff ℝ 1
        (Function.uncurry fun s x ↦ (P.ρₘ s x * P.Vₘ s x ^ 2 + P.Eₘ s x ^ 2) / 2) :=
      ((hρₘ.mul (hVₘ.pow 2)).add (hEₘ.pow 2)).div_const 2
    have huₚ_en : ContDiff ℝ 1
        (Function.uncurry fun s x ↦ (P.ρₚ s x * P.Vₚ s x ^ 2 + P.Eₚ s x ^ 2) / 2) :=
      ((hρₚ.mul (hVₚ.pow 2)).add (hEₚ.pow 2)).div_const 2
    have hfₘ_en : ContDiff ℝ 1
        (Function.uncurry fun s x ↦ P.ρₘ s x * P.Vₘ s x ^ 3 / 2) :=
      (hρₘ.mul (hVₘ.pow 3)).div_const 2
    have hfₚ_en : ContDiff ℝ 1
        (Function.uncurry fun s x ↦ P.ρₚ s x * P.Vₚ s x ^ 3 / 2) :=
      (hρₚ.mul (hVₚ.pow 3)).div_const 2
    exact generalizedRH_conservationLaw hΦ1 ha_energy huₘ_en huₚ_en hfₘ_en hfₚ_en
      (fun φ ↦ (hweak φ).2) ht

end Papers.arxiv_2602_03463
