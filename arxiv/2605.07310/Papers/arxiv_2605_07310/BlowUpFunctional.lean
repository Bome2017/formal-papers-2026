module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Cui Ren, Takiko Sasaki,
   Hiroyuki Takamura, "Lifespan estimate for one dimensional wave equation with semilinear terms
   of spatial derivative", arXiv:2605.07310, https://arxiv.org/abs/2605.07310. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07310.Defs
public import Papers.arxiv_2605_07310.Representation
import Papers.arxiv_2605_07310.SubcriticalBlowUpLemma
import Papers.arxiv_2605_07310.CriticalSlicingLemma
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Blow-Up Functional Method and Lifespan Upper Bounds (Section 3, Theorem 2.1, Remark 2.1)

Blow-up analysis and upper lifespan estimates for classical $C^2$ solutions of
$$u_{tt} - u_{xx} = \frac{|u_x|^p}{\langle x \rangle^a} \quad \text{in } \mathbb{R} \times (0, T),$$
with compactly supported nonnegative nontrivial initial data $(f, g)$ satisfying either
$f \not\equiv 0$ (`\eqref{fg1}`) or $g \not\equiv 0$ (`\eqref{fg2}`), in both the subcritical
regime $a < 1$ and the critical regime $a = 1$.

## Main declarations

- `stripFunctional`, `stripFunctional_def`: forward-strip blow-up functional
  $H(t) = \int_{E_0}^t (t - s) \int_{s + r_1}^{s + r_2} w(x) u(x, s)\,dx\,ds$.
- `thm1_blowup_subcritical`, `thm1_blowup_critical`, `thm1_blowup`: Theorem 2.1 (`\label{thm1}`,
  `\eqref{T1}`), nonexistence of classical solutions beyond the sharp lifespan threshold.
- `thm1_lifespan_subcritical`, `thm1_lifespan_critical`, `thm1_lifespan`: Remark 2.1 upper bounds on
  `lifespan p a ε f g` for small $0 < \varepsilon \le \varepsilon_1$.

## Formalization Notes

None affecting mathematical validity. Note a minor typographical slip in the displayed definition of
$D_9$ at `LRST_arXiv.tex:654`, which writes $D_7$ in place of $D_8$ from line 649
($\frac{D_5 D_8}{2} D_6^{-p} R_1^{-2(p-1)}$); the proof here uses $D_8$ directly from line 649.
-/

public section

namespace Papers.arxiv_2605_07310

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ENNReal Interval

/-! ### Moving-integral continuity, rectangle Fubini, and double-integral identities -/

private lemma continuousOn_integral_zero_one {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {F : X → ℝ → ℝ} {s : Set X} (hs : IsCompact s)
    (hF : ContinuousOn (Function.uncurry F) (s ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦ ∫ θ in (0 : ℝ)..1, F x θ) s := by
  by_cases hne : s.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    obtain ⟨p₀, _, hp₀⟩ := (hs.prod isCompact_Icc).exists_isMaxOn
      ⟨(x₀, 0), hx₀, left_mem_Icc.mpr zero_le_one⟩ (continuous_norm.comp_continuousOn hF)
    rw [show (fun x ↦ ∫ θ in (0 : ℝ)..1, F x θ) = fun x ↦ ∫ θ in Ioc (0 : ℝ) 1, F x θ from
      funext fun _ ↦ intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ ‖Function.uncurry F p₀‖)
      (fun x hx ↦ ((hF.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hθ ↦ ⟨hx, hθ⟩).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      (fun x hx ↦ (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦
        isMaxOn_iff.mp hp₀ (x, θ) ⟨hx, Ioc_subset_Icc_self hθ⟩)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hθ ↦
        hF.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, Ioc_subset_Icc_self hθ⟩)
  · rw [not_nonempty_iff_eq_empty.mp hne]; exact continuousOn_empty _

private lemma continuousOn_moving_integral {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {H : ℝ → ℝ → ℝ} {a b c : X → ℝ} {s : Set X} {u t : Set ℝ}
    (hs : IsCompact s) (hH : ContinuousOn (Function.uncurry H) (u ×ˢ t))
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s)
    (habu : ∀ x ∈ s, ∀ θ ∈ Icc (0 : ℝ) 1, (b x - a x) * θ + a x ∈ u) (hct : MapsTo c s t) :
    ContinuousOn (fun x ↦ ∫ z in (a x)..(b x), H z (c x)) s := by
  have ha1 := ha.comp continuousOn_fst (mapsTo_fst_prod (t := Icc (0 : ℝ) 1))
  have hb1 := hb.comp continuousOn_fst (mapsTo_fst_prod (t := Icc (0 : ℝ) 1))
  have hc1 := hc.comp continuousOn_fst (mapsTo_fst_prod (t := Icc (0 : ℝ) 1))
  refine ((hb.sub ha).mul (continuousOn_integral_zero_one
    (F := fun x θ ↦ H ((b x - a x) * θ + a x) (c x)) hs
    (hH.comp ((((hb1.sub ha1).mul continuousOn_snd).add ha1).prodMk hc1)
      fun q hq ↦ ⟨habu q.1 hq.1 q.2 hq.2, hct hq.1⟩))).congr fun x _ ↦ ?_
  simpa [smul_eq_mul, sub_add_cancel] using (intervalIntegral.smul_integral_comp_mul_add
    (f := fun z ↦ H z (c x)) (a := 0) (b := 1) (b x - a x) (a x)).symm

private lemma continuousOn_integral_rect {a b c d : ℝ} {G : ℝ → ℝ → ℝ}
    (hcd : c ≤ d) (hG : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun x ↦ ∫ s in c..d, G x s) (Icc a b) := by
  refine ((continuousOn_const (c := d - c)).mul (continuousOn_integral_zero_one
    (F := fun x θ ↦ G x ((d - c) * θ + c)) isCompact_Icc
    (hG.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1, (d - c) * q.2 + c)).continuousOn
      fun _ hq ↦ ⟨hq.1, by dsimp; nlinarith [hq.2.1, hq.2.2],
        by dsimp; nlinarith [hq.2.1, hq.2.2]⟩))).congr fun x _ ↦ ?_
  simpa [smul_eq_mul, sub_add_cancel] using
    (intervalIntegral.smul_integral_comp_mul_add (f := G x) (a := 0) (b := 1) (d - c) c).symm

private lemma continuousOn_prefix_integral {g : ℝ → ℝ} {E₀ t : ℝ}
    (hg : ContinuousOn g (Icc E₀ t)) :
    ContinuousOn (fun s ↦ ∫ r in E₀..s, g r) (Icc E₀ t) :=
  (continuousOn_moving_integral (H := fun r _ ↦ g r) isCompact_Icc
    (hg.comp (f := fun q : ℝ × ℝ ↦ q.1) continuousOn_fst fun _ hq ↦ hq.1)
    continuousOn_const continuousOn_id continuousOn_id
    (fun _ hs _ hθ ↦ by
      dsimp only [id_eq]
      exact ⟨by nlinarith [hs.1, hθ.1, hθ.2], by nlinarith [hs.1, hs.2, hθ.1, hθ.2]⟩)
    (fun _ hs ↦ hs)).congr fun _ _ ↦ rfl

private lemma continuousOn_Ico_of_Icc_mid {f : ℝ → ℝ} {E₀ T : ℝ}
    (h : ∀ t ∈ Ico E₀ T, ContinuousOn f (Icc E₀ ((t + T) / 2))) :
    ContinuousOn f (Ico E₀ T) := fun t ht ↦
  (h t ht t ⟨ht.1, by linarith [ht.2]⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Iio ((t + T) / 2), isOpen_Iio, show t < (t + T) / 2 by linarith [ht.2],
      fun _ hx ↦ ⟨hx.2.1, hx.1.le⟩⟩)

private lemma intervalIntegral_swap_rect {a b c d : ℝ} {G : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hG : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ s in c..d, G x s) = ∫ s in c..d, ∫ x in a..b, G x s := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine MeasureTheory.integral_integral_swap (μ := volume.restrict (Ioc a b))
    (ν := volume.restrict (Ioc c d)) ?_
  rw [Measure.prod_restrict]
  exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma double_integral_const_mul (c a b : ℝ) (g : ℝ → ℝ) :
    (∫ s in a..b, ∫ r in a..s, c * g r) = c * ∫ s in a..b, ∫ r in a..s, g r := by
  rw [intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_const_mul c g,
    intervalIntegral.integral_const_mul]

private lemma integral_sub_mul_eq_double_integral {g : ℝ → ℝ} {E₀ t : ℝ}
    (ht : E₀ ≤ t) (hg : ContinuousOn g (Icc E₀ t)) :
    (∫ s in E₀..t, (t - s) * g s) = ∫ s in E₀..t, ∫ r in E₀..s, g r := by
  let gExt : ℝ → ℝ := fun r ↦ g (max E₀ (min t r))
  have hgExt_cont : Continuous gExt :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
  have hgExt_eq : ∀ r ∈ Icc E₀ t, gExt r = g r := fun r hr ↦ by
    dsimp [gExt]; rw [min_eq_right hr.2, max_eq_right hr.1]
  let V : ℝ → ℝ := fun s ↦ ∫ r in E₀..s, gExt r
  have hV_deriv : ∀ s : ℝ, HasDerivAt V (gExt s) s :=
    fun s ↦ (hgExt_cont.integral_hasStrictDerivAt E₀ s).hasDerivAt
  have hV_cont : Continuous V :=
    continuous_iff_continuousAt.mpr fun s ↦ (hV_deriv s).differentiableAt.continuousAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := E₀) (b := t)
    (f := fun r ↦ (t - r) * V r)
    (fun s _ ↦ (((hasDerivAt_id' s).const_sub t).mul (hV_deriv s)).congr_deriv (by ring))
    ((by fun_prop : Continuous fun s ↦ (t - s) * gExt s - V s).intervalIntegrable E₀ t)
  have hsub := intervalIntegral.integral_sub (μ := volume)
    ((by fun_prop : Continuous fun s ↦ (t - s) * gExt s).intervalIntegrable E₀ t)
    (hV_cont.intervalIntegrable E₀ t)
  have h0 : (t - t) * V t - (t - E₀) * V E₀ = 0 := by simp [V]
  have h1 : (∫ s in E₀..t, (t - s) * g s) = ∫ s in E₀..t, (t - s) * gExt s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le ht] at hs; rw [hgExt_eq s hs]
  have h2 : (∫ s in E₀..t, V s) = ∫ s in E₀..t, ∫ r in E₀..s, g r :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs
      exact intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hs.1] at hr; exact hgExt_eq r ⟨hr.1, hr.2.trans hs.2⟩
  linarith

private lemma integral_sub_right_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a c)) (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫ x in b..c, f x ≤ ∫ x in a..c, f x := by
  have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hf.mono (Icc_subset_Icc_right hbc)).intervalIntegrable_of_Icc hab)
    ((hf.mono (Icc_subset_Icc_left hab)).intervalIntegrable_of_Icc hbc)
  linarith [intervalIntegral.integral_nonneg (μ := volume) hab hnn]

private lemma integral_sub_left_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a c)) (hnn : ∀ x ∈ Icc b c, 0 ≤ f x) :
    ∫ x in a..b, f x ≤ ∫ x in a..c, f x := by
  have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hf.mono (Icc_subset_Icc_right hbc)).intervalIntegrable_of_Icc hab)
    ((hf.mono (Icc_subset_Icc_left hab)).intervalIntegrable_of_Icc hbc)
  linarith [intervalIntegral.integral_nonneg (μ := volume) hbc hnn]

private lemma continuousOn_dyadic_integral {φ : ℝ → ℝ} {E₀ t : ℝ}
    (ht : 4 * E₀ ≤ t) (hE₀ : 0 ≤ E₀) (hφ : ContinuousOn φ (Icc E₀ t)) :
    ContinuousOn (fun s ↦ ∫ r in (s / 2)..s, φ r) (Icc (t / 2) t) :=
  (continuousOn_moving_integral (H := fun r _ ↦ φ r) isCompact_Icc
    (hφ.comp (f := fun q : ℝ × ℝ ↦ q.1) continuousOn_fst fun _ hq ↦ hq.1)
    ((continuousOn_id (s := Icc (t / 2) t)).div_const 2)
    (continuousOn_id (s := Icc (t / 2) t)) (continuousOn_id (s := Icc (t / 2) t))
    (fun s hs θ hθ ↦ by
      have h1 := hθ.1; have h2 := hθ.2; dsimp only [id_eq]
      exact ⟨by nlinarith [hs.1, ht], by nlinarith [hs.1, hs.2]⟩)
    (fun s hs ↦ show s ∈ Icc E₀ t from ⟨by linarith [hs.1], hs.2⟩)).congr fun _ _ ↦ rfl

private lemma double_integral_mono_lower {g φ : ℝ → ℝ} {E₀ E₁ t : ℝ}
    (hE : E₀ ≤ E₁) (ht : E₁ ≤ t) (hg_cont : ContinuousOn g (Icc E₀ t))
    (hφ_cont : ContinuousOn φ (Icc E₁ t)) (hg_nn : ∀ r ∈ Icc E₀ t, 0 ≤ g r)
    (hle : ∀ r ∈ Icc E₁ t, φ r ≤ g r) :
    (∫ s in E₁..t, ∫ r in E₁..s, φ r) ≤ ∫ s in E₀..t, ∫ r in E₀..s, g r := by
  have hG_cont := continuousOn_prefix_integral hg_cont
  have houter := integral_sub_right_le hE ht hG_cont fun _ hs ↦
    intervalIntegral.integral_nonneg hs.1 fun r hr ↦ hg_nn r ⟨hr.1, hr.2.trans (hs.2.trans ht)⟩
  have hmono : (∫ s in E₁..t, ∫ r in E₁..s, φ r) ≤ ∫ s in E₁..t, ∫ r in E₀..s, g r :=
    intervalIntegral.integral_mono_on ht
      ((continuousOn_prefix_integral hφ_cont).intervalIntegrable_of_Icc ht)
      ((hG_cont.mono (Icc_subset_Icc_left hE)).intervalIntegrable_of_Icc ht) fun s hs ↦
      (intervalIntegral.integral_mono_on hs.1
        ((hφ_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
        ((hg_cont.mono (Icc_subset_Icc hE hs.2)).intervalIntegrable_of_Icc hs.1)
        fun r hr ↦ hle r ⟨hr.1, hr.2.trans hs.2⟩).trans
        (integral_sub_right_le hE hs.1 (hg_cont.mono (Icc_subset_Icc_right hs.2))
          fun r hr ↦ hg_nn r ⟨hr.1, hr.2.trans ht⟩)
  exact hmono.trans houter

private lemma double_integral_dyadic_lower {φ : ℝ → ℝ} {E₀ t : ℝ}
    (ht : 4 * E₀ ≤ t) (hE₀ : 0 ≤ E₀)
    (hφ_cont : ContinuousOn φ (Icc E₀ t)) (hφ_nn : ∀ r ∈ Icc E₀ t, 0 ≤ φ r) :
    (∫ s in (t / 2)..t, ∫ r in (s / 2)..s, φ r) ≤ ∫ s in E₀..t, ∫ r in E₀..s, φ r := by
  have hhalf : E₀ ≤ t / 2 := (by linarith); have ht2 : t / 2 ≤ t := (by linarith)
  have hG_cont := continuousOn_prefix_integral hφ_cont
  have houter := integral_sub_right_le hhalf ht2 hG_cont fun _ hs ↦
    intervalIntegral.integral_nonneg hs.1 fun r hr ↦ hφ_nn r ⟨hr.1, hr.2.trans (hs.2.trans ht2)⟩
  exact (intervalIntegral.integral_mono_on ht2
    ((continuousOn_dyadic_integral ht hE₀ hφ_cont).intervalIntegrable_of_Icc (μ := volume) ht2)
    ((hG_cont.mono (Icc_subset_Icc_left hhalf)).intervalIntegrable_of_Icc (μ := volume) ht2)
    fun s hs ↦ integral_sub_right_le (by linarith [hs.1]) (by linarith [hs.1])
      (hφ_cont.mono (Icc_subset_Icc_right hs.2))
      fun r hr ↦ hφ_nn r ⟨hr.1, hr.2.trans (by linarith [hs.2])⟩).trans houter

/-! ### Characteristic Duhamel triangle inequality and iterated Hölder bound -/

private lemma duhamel_triangle_strip_ge {h : ℝ → ℝ} {r₁ r₂ t s : ℝ}
    (hh_cont : Continuous h) (hh_nn : ∀ y, 0 ≤ h y) (hr : r₁ ≤ r₂) (ht_pos : 0 < t)
    (hR₁ : r₂ - r₁ ≤ 2 * t) (hs : s ∈ Icc 0 t) :
    ((t - s) / t) * (∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * h y) ≤
      ∫ x in (t + r₁)..(t + r₂), ∫ y in (x - t + s)..(x + t - s), h y := by
  set A : ℝ := s + r₁; set B : ℝ := s + r₂; set Δ : ℝ := 2 * (t - s)
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; linarith [hs.2]
  let H₁ : ℝ → ℝ := fun z ↦ ∫ y in A..z, h y
  have hH₁_deriv : ∀ z : ℝ, HasDerivAt H₁ (h z) z :=
    fun z ↦ (hh_cont.integral_hasStrictDerivAt A z).hasDerivAt
  have hH₁_cont : Continuous H₁ :=
    continuous_iff_continuousAt.mpr fun z ↦ (hH₁_deriv z).differentiableAt.continuousAt
  have hH₁_mono : Monotone H₁ := fun z₁ z₂ hz ↦ by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hh_cont.intervalIntegrable A z₁) (hh_cont.intervalIntegrable z₁ z₂)
    dsimp [H₁]; linarith [intervalIntegral.integral_nonneg (μ := volume) hz fun y _ ↦ hh_nn y]
  have hrhs : (∫ x in (t + r₁)..(t + r₂), ∫ y in (x - t + s)..(x + t - s), h y) =
      (∫ z in (A + Δ)..(B + Δ), H₁ z) - ∫ z in A..B, H₁ z := by
    have hinner : ∀ x : ℝ, (∫ y in (x - t + s)..(x + t - s), h y) =
        H₁ (x + t - s) - H₁ (x - t + s) := fun x ↦ by
      have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hh_cont.intervalIntegrable A (x - t + s))
        (hh_cont.intervalIntegrable (x - t + s) (x + t - s))
      dsimp [H₁]; linarith
    simp_rw [hinner]
    have hsub := intervalIntegral.integral_sub (μ := volume)
      ((hH₁_cont.comp (f := fun x ↦ x + t - s) (by fun_prop)).intervalIntegrable (t + r₁) (t + r₂))
      ((hH₁_cont.comp (f := fun x ↦ x - t + s) (by fun_prop)).intervalIntegrable (t + r₁) (t + r₂))
    dsimp only [Function.comp_apply] at hsub
    have hf1 : (fun x ↦ H₁ (x + t - s)) = fun x ↦ H₁ (x + (t - s)) :=
      funext fun _ ↦ congrArg H₁ (by ring)
    have hf2 : (fun x ↦ H₁ (x - t + s)) = fun x ↦ H₁ (x + (-t + s)) :=
      funext fun _ ↦ congrArg H₁ (by ring)
    rw [hsub, hf1, hf2, intervalIntegral.integral_comp_add_right H₁ (t - s),
      intervalIntegral.integral_comp_add_right H₁ (-t + s)]
    congr 1 <;> [congr 1 <;> (dsimp [A, B, Δ]; ring); congr 1 <;> (dsimp [A, B]; ring)]
  set c : ℝ := min B (A + Δ)
  have hAc : A ≤ c := le_min hAB (by linarith); have hcB : c ≤ B := min_le_left _ _
  have hstep1 : (∫ z in A..c, (H₁ B - H₁ z)) ≤
      (∫ z in (A + Δ)..(B + Δ), H₁ z) - ∫ z in A..B, H₁ z := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hH₁_cont.intervalIntegrable _ _)]
    by_cases hcase : B ≤ A + Δ
    · rw [show c = B from min_eq_left hcase]
      have hgeB : (∫ _ in A..B, H₁ B) ≤ ∫ z in (A + Δ)..(B + Δ), H₁ z := by
        rw [(show (∫ _ in A..B, H₁ B) = ∫ _ in (A + Δ)..(B + Δ), H₁ B by simp [smul_eq_mul])]
        exact intervalIntegral.integral_mono_on (by linarith)
          (continuous_const.intervalIntegrable _ _) (hH₁_cont.intervalIntegrable _ _)
          fun _ hz ↦ hH₁_mono (hcase.trans hz.1)
      linarith
    · push Not at hcase; rw [show c = A + Δ from min_eq_right hcase.le]
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hH₁_cont.intervalIntegrable A (A + Δ)) (hH₁_cont.intervalIntegrable (A + Δ) B)
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hH₁_cont.intervalIntegrable (A + Δ) B) (hH₁_cont.intervalIntegrable B (B + Δ))
      have hgeB : (∫ _ in A..(A + Δ), H₁ B) ≤ ∫ z in B..(B + Δ), H₁ z := by
        rw [(show (∫ _ in A..(A + Δ), H₁ B) = ∫ _ in B..(B + Δ), H₁ B by simp [smul_eq_mul])]
        exact intervalIntegral.integral_mono_on (by linarith)
          (continuous_const.intervalIntegrable _ _) (hH₁_cont.intervalIntegrable _ _)
          fun _ hz ↦ hH₁_mono hz.1
      linarith
  have hibp₀ : (∫ z in A..c, (H₁ B - H₁ z)) =
      (c - A) * (H₁ B - H₁ c) + ∫ y in A..c, (y - A) * h y := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := A) (b := c)
      (f := fun w ↦ (w - A) * (H₁ B - H₁ w))
      (fun z _ ↦ (((hasDerivAt_id' z).sub_const (A : ℝ)).mul
        ((hH₁_deriv z).const_sub (H₁ B : ℝ))).congr_deriv (by ring))
      ((by have := hH₁_cont; have := hh_cont; fun_prop :
        Continuous fun w : ℝ ↦ (H₁ B - H₁ w) - (w - A) * h w).intervalIntegrable _ _)
    have hsub := intervalIntegral.integral_sub (a := A) (b := c) (μ := volume)
      ((by have := hH₁_cont; fun_prop : Continuous fun w : ℝ ↦ H₁ B - H₁ w).intervalIntegrable _ _)
      ((by have := hh_cont; fun_prop : Continuous fun w : ℝ ↦ (w - A) * h w).intervalIntegrable _ _)
    rw [sub_self, zero_mul, sub_zero, hsub] at hftc
    change (∫ z in A..c, (H₁ B - H₁ z)) - ∫ y in A..c, (y - A) * h y =
      (c - A) * (H₁ B - H₁ c) at hftc
    linarith
  have hibp : (∫ z in A..c, (H₁ B - H₁ z)) =
      ((c - A) * ∫ y in c..B, h y) + ∫ y in A..c, (y - A) * h y := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hh_cont.intervalIntegrable A c) (hh_cont.intervalIntegrable c B)
    exact hibp₀.trans (congrArg (fun x ↦ (c - A) * x + ∫ y in A..c, (y - A) * h y)
      (by dsimp [H₁]; linarith : H₁ B - H₁ c = ∫ y in c..B, h y))
  have hstep2 : ((t - s) / t) * (∫ y in A..B, (y - A) * h y) ≤
      ((c - A) * ∫ y in c..B, h y) + ∫ y in A..c, (y - A) * h y := by
    have hcont_lin : Continuous fun y : ℝ ↦ (y - A) * h y := by have := hh_cont; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_lin.intervalIntegrable A c) (hcont_lin.intervalIntegrable c B), mul_add]
    have hleft : ((t - s) / t) * (∫ y in A..c, (y - A) * h y) ≤ ∫ y in A..c, (y - A) * h y := by
      have hnn : 0 ≤ ∫ y in A..c, (y - A) * h y :=
        intervalIntegral.integral_nonneg hAc fun y hy ↦ mul_nonneg (by linarith [hy.1]) (hh_nn y)
      nlinarith [(div_le_one ht_pos).mpr (by linarith [hs.1] : t - s ≤ t)]
    have hright : ((t - s) / t) * (∫ y in c..B, (y - A) * h y) ≤ (c - A) * ∫ y in c..B, h y := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hcB
        ((continuous_const.mul hcont_lin).intervalIntegrable _ _)
        ((continuous_const.mul hh_cont).intervalIntegrable _ _) fun y hy ↦ ?_
      rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (hh_nn y)
      by_cases hcase : B ≤ A + Δ
      · have hc_eq : c = B := min_eq_left hcase
        rw [hc_eq, le_antisymm hy.2 (hc_eq ▸ hy.1)]
        nlinarith [hAB, (div_le_one ht_pos).mpr (by linarith [hs.1] : t - s ≤ t)]
      · push Not at hcase; rw [show c = A + Δ from min_eq_right hcase.le, add_sub_cancel_left]
        exact (mul_le_mul_of_nonneg_left (by dsimp [A, B] at hy; linarith [hy.2] : y - A ≤ 2 * t)
          (div_nonneg (by linarith [hs.2]) ht_pos.le)).trans_eq
          (by dsimp [Δ]; field_simp [ht_pos.ne'])
    linarith
  rw [hrhs, intervalIntegral.integral_congr (g := fun y ↦ (y - A) * h y) fun _ _ ↦ by ring]
  exact hstep2.trans (hibp ▸ hstep1)

private lemma rpow_tangent_ineq {γ x y : ℝ} (hγ : 1 ≤ γ) (hx : 0 ≤ x) (hy : 0 < y) :
    y ^ γ + γ * y ^ (γ - 1) * (x - y) ≤ x ^ γ := by
  have hconv := convexOn_rpow hγ
  have hderiv := Real.hasDerivAt_rpow_const (p := γ) (Or.inl hy.ne')
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hslope := hconv.slope_le_of_hasDerivAt hx hy.le hxy hderiv
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxy)] at hslope; linarith
  · simp
  · have hslope := hconv.le_slope_of_hasDerivAt hy.le hx hyx hderiv
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hyx)] at hslope; linarith

private lemma iterated_holder_bound {p E₀ t r₁ r₂ : ℝ} {ω α : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hp : 1 < p) (ht : E₀ ≤ t) (hr : r₁ ≤ r₂)
    (hω_cont : ContinuousOn ω (Icc E₀ t)) (hω_nn : ∀ s ∈ Icc E₀ t, 0 ≤ ω s)
    (hα_cont : ContinuousOn α (Icc E₀ t)) (hα_nn : ∀ s ∈ Icc E₀ t, 0 ≤ α s)
    (hψ_cont : ContinuousOn (Function.uncurry ψ) (univ ×ˢ Icc E₀ t))
    (hψ_nn : ∀ y, ∀ s ∈ Icc E₀ t, 0 ≤ ψ y s) :
    (∫ s in E₀..t, ω s * α s * ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * ψ y s) ^ p ≤
      (∫ s in E₀..t, ω s * (α s) ^ p *
        ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * (ψ y s) ^ p) *
      (∫ s in E₀..t, ω s * ∫ y in (s + r₁)..(s + r₂), (y - s - r₁)) ^ (p - 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  set L : ℝ := ∫ s in E₀..t, ω s * α s * ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * ψ y s
  set Ap : ℝ :=
    ∫ s in E₀..t, ω s * (α s) ^ p * ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * (ψ y s) ^ p
  set B₀ : ℝ := ∫ s in E₀..t, ω s * ∫ y in (s + r₁)..(s + r₂), (y - s - r₁)
  have hI_cont : ∀ q : ℝ, 0 ≤ q → ContinuousOn
      (fun s ↦ ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * (ψ y s) ^ q) (Icc E₀ t) := fun q hq ↦
    continuousOn_moving_integral (H := fun y s ↦ (y - s - r₁) * (ψ y s) ^ q) isCompact_Icc
      (((continuousOn_fst.sub continuousOn_snd).sub continuousOn_const).mul
        (hψ_cont.rpow_const fun _ _ ↦ Or.inr hq))
      (continuousOn_id.add continuousOn_const) (continuousOn_id.add continuousOn_const)
      continuousOn_id (fun _ _ _ _ ↦ mem_univ _) (fun _ h ↦ h)
  have hI1_cont : ContinuousOn
      (fun s ↦ ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * ψ y s) (Icc E₀ t) :=
    (hI_cont 1 zero_le_one).congr fun _ _ ↦
      intervalIntegral.integral_congr fun _ _ ↦ by simp only [Real.rpow_one]
  have hI0_cont : ContinuousOn (fun s ↦ ∫ y in (s + r₁)..(s + r₂), (y - s - r₁)) (Icc E₀ t) :=
    (hI_cont 0 le_rfl).congr fun _ _ ↦
      intervalIntegral.integral_congr fun _ _ ↦ by simp only [Real.rpow_zero, mul_one]
  have hL_nn : 0 ≤ L := intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (mul_nonneg (hω_nn s hs) (hα_nn s hs))
      (intervalIntegral.integral_nonneg (by linarith) fun y hy ↦
        mul_nonneg (by linarith [hy.1]) (hψ_nn y s hs))
  have hAp_nn : 0 ≤ Ap := intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (mul_nonneg (hω_nn s hs) (Real.rpow_nonneg (hα_nn s hs) _))
      (intervalIntegral.integral_nonneg (by linarith) fun y hy ↦
        mul_nonneg (by linarith [hy.1]) (Real.rpow_nonneg (hψ_nn y s hs) _))
  have hB₀_nn : 0 ≤ B₀ := intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (hω_nn s hs)
      (intervalIntegral.integral_nonneg (by linarith) fun y hy ↦ by linarith [hy.1])
  have hyoung : ∀ μ : ℝ, 0 < μ → p * μ ^ (p - 1) * L ≤ Ap + (p - 1) * μ ^ p * B₀ := by
    intro μ hμ
    have hμp : μ ^ (p - 1) * μ = μ ^ p := by
      simpa [sub_add_cancel] using (Real.rpow_add_one' hμ.le (by linarith : p - 1 + 1 ≠ 0)).symm
    have hinner_le : ∀ s ∈ Icc E₀ t,
        p * μ ^ (p - 1) * (ω s * α s * ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * ψ y s) ≤
          (ω s * (α s) ^ p * ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * (ψ y s) ^ p) +
          (p - 1) * μ ^ p * (ω s * ∫ y in (s + r₁)..(s + r₂), (y - s - r₁)) := by
      intro s hs
      have hψs : ContinuousOn (fun y ↦ ψ y s) (Icc (s + r₁) (s + r₂)) :=
        hψ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ ⟨mem_univ _, hs⟩
      have hlin : ContinuousOn (fun y : ℝ ↦ y - s - r₁) (Icc (s + r₁) (s + r₂)) := by fun_prop
      have hcL : ContinuousOn (fun y ↦ p * μ ^ (p - 1) * (ω s * α s * ((y - s - r₁) * ψ y s)))
          (Icc (s + r₁) (s + r₂)) :=
        continuousOn_const.mul (continuousOn_const.mul (hlin.mul hψs))
      have hcR1 : ContinuousOn (fun y ↦ ω s * (α s) ^ p * ((y - s - r₁) * (ψ y s) ^ p))
          (Icc (s + r₁) (s + r₂)) :=
        continuousOn_const.mul (hlin.mul (hψs.rpow_const fun _ _ ↦ Or.inr hp_pos.le))
      have hcR2 : ContinuousOn (fun y ↦ (p - 1) * μ ^ p * (ω s * (y - s - r₁)))
          (Icc (s + r₁) (s + r₂)) := continuousOn_const.mul (continuousOn_const.mul hlin)
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : s + r₁ ≤ s + r₂)
        (hcL.intervalIntegrable_of_Icc (by linarith))
        ((hcR1.add hcR2).intervalIntegrable_of_Icc (by linarith)) fun y hy ↦ by
          have htan := rpow_tangent_ineq hp.le (mul_nonneg (hα_nn s hs) (hψ_nn y s hs)) hμ
          rw [Real.mul_rpow (hα_nn s hs) (hψ_nn y s hs)] at htan
          exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left
            (by nlinarith [htan, hμp] : p * μ ^ (p - 1) * (α s * ψ y s) ≤
              (α s) ^ p * (ψ y s) ^ p + (p - 1) * μ ^ p)
            (mul_nonneg (hω_nn s hs) (by linarith [hy.1] : 0 ≤ y - s - r₁))).trans_eq
              (by dsimp only [Pi.add_apply]; ring))
      simp only [Pi.add_apply] at hmono
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hcR1.intervalIntegrable_of_Icc (by linarith))
          (hcR2.intervalIntegrable_of_Icc (by linarith)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hmono
      exact hmono
    have hcL_out : ContinuousOn (fun s ↦ p * μ ^ (p - 1) *
        (ω s * α s * ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * ψ y s)) (Icc E₀ t) :=
      continuousOn_const.mul ((hω_cont.mul hα_cont).mul hI1_cont)
    have hc_rhs1 : ContinuousOn (fun s ↦ ω s * (α s) ^ p *
        ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * (ψ y s) ^ p) (Icc E₀ t) :=
      (hω_cont.mul (hα_cont.rpow_const fun _ _ ↦ Or.inr hp_pos.le)).mul (hI_cont p hp_pos.le)
    have hc_rhs2 : ContinuousOn (fun s ↦ (p - 1) * μ ^ p *
        (ω s * ∫ y in (s + r₁)..(s + r₂), (y - s - r₁))) (Icc E₀ t) :=
      continuousOn_const.mul (hω_cont.mul hI0_cont)
    have houter := intervalIntegral.integral_mono_on (μ := volume) ht
      (hcL_out.intervalIntegrable_of_Icc ht)
      ((hc_rhs1.add hc_rhs2).intervalIntegrable_of_Icc ht) hinner_le
    simp only [Pi.add_apply] at houter
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hc_rhs1.intervalIntegrable_of_Icc ht)
        (hc_rhs2.intervalIntegrable_of_Icc ht), intervalIntegral.integral_const_mul] at houter
    exact houter
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · rw [← hL0, Real.zero_rpow hp_pos.ne']; exact mul_nonneg hAp_nn (Real.rpow_nonneg hB₀_nn _)
  · rcases eq_or_lt_of_le hB₀_nn with hB0 | hB₀_pos
    · exfalso; set μ₀ : ℝ := (Ap / (p * L) + 1) ^ (1 / (p - 1))
      have hbase_pos : 0 < Ap / (p * L) + 1 := by positivity
      have hy := hyoung μ₀ (Real.rpow_pos_of_pos hbase_pos _)
      rw [← hB0, mul_zero, add_zero, (show μ₀ ^ (p - 1) = Ap / (p * L) + 1 by
        dsimp [μ₀]; rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hp1_pos.ne',
          Real.rpow_one])] at hy
      have hcalc : p * (Ap / (p * L) + 1) * L = Ap + p * L := by field_simp [hp_pos.ne', hL_pos.ne']
      nlinarith [mul_pos hp_pos hL_pos]
    · have hy := hyoung (L / B₀) (div_pos hL_pos hB₀_pos)
      have hB_p1 : 0 < B₀ ^ (p - 1) := Real.rpow_pos_of_pos hB₀_pos _
      have hrp : ∀ z : ℝ, 0 < z → z ^ (p - 1) * z = z ^ p := fun z hz ↦ by
        simpa [sub_add_cancel] using (Real.rpow_add_one' hz.le (by linarith : p - 1 + 1 ≠ 0)).symm
      rw [mul_assoc, (show (L / B₀) ^ (p - 1) * L = L ^ p / B₀ ^ (p - 1) by
          rw [Real.div_rpow hL_pos.le hB₀_pos.le, div_mul_eq_mul_div, hrp L hL_pos]),
        mul_assoc, (show (L / B₀) ^ p * B₀ = L ^ p / B₀ ^ (p - 1) by
          rw [Real.div_rpow hL_pos.le hB₀_pos.le, ← hrp B₀ hB₀_pos]
          field_simp [hB_p1.ne', hB₀_pos.ne'])] at hy
      exact (div_le_iff₀ hB_p1).mp (by linarith)

private lemma integral_linear_strip (s r₁ r₂ : ℝ) :
    ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) = (r₂ - r₁) ^ 2 / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s + r₁) (b := s + r₂)
    (f := fun z ↦ (z - s - r₁) * (z - s - r₁) / 2) (f' := fun y ↦ y - s - r₁) (fun y _ ↦
      ((((hasDerivAt_id' y).sub_const s).sub_const r₁).mul
        (((hasDerivAt_id' y).sub_const s).sub_const r₁) |>.div_const 2).congr_deriv (by ring))
    (((continuous_id.sub continuous_const).sub continuous_const).intervalIntegrable _ _)]
  ring

private lemma rpow_mul_inv_eq {C ε γ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    (C * ε⁻¹) ^ γ = C ^ γ * ε ^ (-γ) := by
  rw [Real.mul_rpow hC (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le γ, ← Real.rpow_neg hε.le]

private lemma rpow_threshold_le_of_le_eps1 {C L γ ε : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hγ : 0 < γ) (hε : 0 < ε)
    (hε_le : ε ≤ (C / L) ^ (1 / γ)) : L ≤ C * ε ^ (-γ) := by
  have h1 := (Real.rpow_le_rpow hε.le hε_le hγ.le).trans_eq (by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one])
  rw [Real.rpow_neg hε.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hε _)]
  linarith [mul_le_mul_of_nonneg_left h1 hL.le, (show L * (C / L) = C by field_simp [hL.ne'])]

private lemma integral_rpow_half_to_self {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    ∫ r in (s / 2)..s, r ^ (q - 1) = ((1 - (1 / 2) ^ q) / q) * s ^ q := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s / 2) (b := s)
    (f := fun z : ℝ ↦ z ^ q / q) (f' := fun r ↦ r ^ (q - 1)) (fun r hr ↦ by
      rw [uIcc_of_le (by linarith)] at hr
      exact ((Real.hasDerivAt_rpow_const (p := q)
        (Or.inl (by linarith [hr.1] : 0 < r).ne')).div_const q).congr_deriv
        (mul_div_cancel_left₀ _ hq.ne'))
    (((continuousOn_id (s := Icc (s / 2) s)).rpow_const fun r hr ↦
      Or.inl (by linarith [hr.1] : 0 < r).ne').intervalIntegrable_of_Icc (by linarith))]
  rw [show (s / 2) ^ q = (1 / 2) ^ q * s ^ q by
    rw [div_eq_mul_inv, Real.mul_rpow hs.le (by positivity), one_div, mul_comm],
    ← sub_div, ← one_sub_mul, div_mul_eq_mul_div, mul_comm]

private lemma integral_inv_eq_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in a..b, r⁻¹ = Real.log (b / a) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (f := Real.log)
    (f' := fun r ↦ r⁻¹)
    (fun r hr ↦ by rw [uIcc_of_le hab] at hr; exact Real.hasDerivAt_log (ha.trans_le hr.1).ne')
    (((continuousOn_id (s := Icc a b)).inv₀ fun r hr ↦
      (ha.trans_le hr.1).ne').intervalIntegrable_of_Icc hab),
    ← Real.log_div (ha.trans_le hab).ne' ha.ne']

private lemma integral_linear_moment_strip_le {E₀ r r₁ r₂ R₁ : ℝ}
    (hr : E₀ ≤ r) (hE₀ : 0 ≤ E₀) (hR₁ : R₁ = (r₂ - r₁) / 2) :
    (∫ s in E₀..r, (r - s) * ∫ y in (s + r₁)..(s + r₂), (y - s - r₁)) ≤ r ^ 2 * R₁ ^ 2 := by
  rw [intervalIntegral.integral_congr fun _ _ ↦ by rw [integral_linear_strip],
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := E₀) (b := r)
      (f := fun z ↦ -((r - z) * (r - z)) / 2) (f' := fun s ↦ r - s) (fun s _ ↦
        ((((hasDerivAt_id' s).const_sub (r : ℝ)).mul
          ((hasDerivAt_id' s).const_sub (r : ℝ))).neg.div_const 2).congr_deriv (by ring))
      ((continuous_const.sub continuous_id).intervalIntegrable _ _),
    show (r₂ - r₁) ^ 2 / 2 = 2 * R₁ ^ 2 by rw [hR₁]; ring]
  nlinarith [sq_le_sq' (by linarith : -r ≤ r - E₀) (by linarith : r - E₀ ≤ r), sq_nonneg R₁]

/-! ### Strip geometry, weight bounds, and initial-data free-wave lower bound -/

private lemma continuous_japaneseWeight_neg (β : ℝ) : Continuous (japaneseWeight (-β)) := by
  rw [show japaneseWeight (-β) = fun y : ℝ ↦ (1 + y ^ 2) ^ ((-β) / 2) from
    funext fun y ↦ japaneseWeight_def (-β) y]
  exact (continuous_const.add (continuous_id.pow 2)).rpow_const fun y ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + y ^ 2).ne'

private lemma strip_coord_bounds {R r₁ r₂ s y : ℝ}
    (hR : 1 ≤ R) (hr₁ : -R - 1 / 2 ≤ r₁) (hr₂ : r₂ ≤ R + 1)
    (hs : 2 * R + 2 ≤ s) (hy : y ∈ Icc (s + r₁) (s + r₂)) : s / 2 ≤ y ∧ y ≤ 2 * s :=
  ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma japaneseWeight_strip_bounds {R r₁ r₂ s y : ℝ} (β : ℝ)
    (hR : 1 ≤ R) (hr₁ : -R - 1 / 2 ≤ r₁) (hr₂ : r₂ ≤ R + 1)
    (hs : 2 * R + 2 ≤ s) (hy : y ∈ Icc (s + r₁) (s + r₂)) :
    2 ^ (-|β|) * s ^ β ≤ japaneseWeight β y ∧ japaneseWeight β y ≤ 2 ^ |β| * s ^ β := by
  have hs_pos : 0 < s := by linarith
  have hy_lo : s / 2 ≤ y := (strip_coord_bounds hR hr₁ hr₂ hs hy).1
  have hy_hi : y ≤ 3 * s / 2 := by linarith [hy.2]
  have hq_lo : (s / 2) ^ 2 ≤ 1 + y ^ 2 := by nlinarith
  have hq_hi : 1 + y ^ 2 ≤ (2 * s) ^ 2 := by nlinarith
  have hsq : ∀ c : ℝ, 0 < c → ((c * s) ^ 2) ^ (β / 2) = c ^ β * s ^ β := fun c hc ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (β / 2) = β by norm_num; ring, Real.mul_rpow hc.le hs_pos.le]
  have hsq_half : ((s / 2) ^ 2) ^ (β / 2) = 2 ^ (-β) * s ^ β := by
    rw [show s / 2 = (2 : ℝ)⁻¹ * s by ring, hsq _ (by positivity),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
  have hsq_two : ((2 * s) ^ 2) ^ (β / 2) = 2 ^ β * s ^ β := hsq 2 two_pos
  rw [japaneseWeight_def]
  by_cases hβ : 0 ≤ β
  · rw [abs_of_nonneg hβ]
    exact ⟨hsq_half ▸ Real.rpow_le_rpow (by positivity) hq_lo (by linarith),
      hsq_two ▸ Real.rpow_le_rpow (by positivity) hq_hi (by linarith)⟩
  · push Not at hβ; rw [abs_of_neg hβ, neg_neg]
    exact ⟨hsq_two ▸ Real.rpow_le_rpow_of_nonpos (by positivity) hq_hi (by linarith),
      hsq_half ▸ Real.rpow_le_rpow_of_nonpos (by positivity) hq_lo (by linarith)⟩

private lemma integral_pos_of_pos_at {φ : ℝ → ℝ} {a b x₀ : ℝ}
    (hφ_cont : Continuous φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hx₀ : 0 < φ x₀) (ha : a < x₀) (hb : x₀ < b) : 0 < ∫ y in a..b, φ y := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hφ_cont.continuousAt (φ x₀ / 2) (half_pos hx₀)
  set η : ℝ := min (δ / 2) (min (x₀ - a) (b - x₀))
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
  have haη : a ≤ x₀ - η := by
    linarith [((min_le_right _ _).trans (min_le_left _ _) : η ≤ x₀ - a)]
  have hbη : x₀ + η ≤ b := by
    linarith [((min_le_right _ _).trans (min_le_right _ _) : η ≤ b - x₀)]
  have hmid : η * φ x₀ ≤ ∫ y in (x₀ - η)..(x₀ + η), φ y := by
    rw [show η * φ x₀ = ∫ _ in (x₀ - η)..(x₀ + η), (φ x₀ / 2) by simp [smul_eq_mul]; ring]
    refine intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (hφ_cont.intervalIntegrable _ _) fun y hy ↦ ?_
    have hηδ : η ≤ δ / 2 := min_le_left _ _
    linarith [abs_lt.mp (Real.dist_eq (φ y) (φ x₀) ▸ hδ (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩))]
  exact (mul_pos hη_pos hx₀).trans_le (hmid.trans
    ((integral_sub_right_le haη (by linarith) hφ_cont.continuousOn fun y _ ↦ hφ_nn y).trans
      (integral_sub_left_le (by linarith) hbη hφ_cont.continuousOn fun y _ ↦ hφ_nn y)))

private lemma continuous_freeWave1D_space {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (t : ℝ) : Continuous (fun x ↦ freeWave1D f g x t) := by
  let G : ℝ → ℝ := fun z ↦ ∫ y in (0 : ℝ)..z, g y
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun z ↦
    ((hg.integral_hasStrictDerivAt 0 z).hasDerivAt).differentiableAt.continuousAt
  have heq : (fun x ↦ freeWave1D f g x t) =
      fun x ↦ (f (x + t) + f (x - t)) / 2 + (G (x + t) - G (x - t)) / 2 := by
    ext x; rw [freeWave1D_eq]
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable 0 (x - t)) (hg.intervalIntegrable (x - t) (x + t))
    dsimp [G]; linarith
  rw [heq]; fun_prop

private lemma exists_strip_freeWave1D_lower_bound {R : ℝ} {f g : ℝ → ℝ}
    (hdata : HasCompactInitialData f g R)
    (hfg : ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, f x₀ ≠ 0)) ∨
      ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, g x₀ ≠ 0))) :
    (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
      ∃ r₁ C₀ : ℝ, -R - 1 / 2 ≤ r₁ ∧ r₁ + 3 / 2 ≤ R + 1 ∧ 0 < C₀ ∧
        ∀ t : ℝ, 2 * R + 2 ≤ t → C₀ ≤ ∫ x in (t + r₁)..(t + (R + 1)), freeWave1D f g x t := by
  have hf_cont := hdata.contDiff_f.continuous; have hg_cont := hdata.contDiff_g.continuous
  have hR1 : 1 ≤ R := hdata.one_le_R
  rcases hfg with ⟨hf_nn, hg_nn, ⟨x₀, hx₀_ne⟩⟩ | ⟨hf_nn, hg_nn, ⟨x₀, hx₀_ne⟩⟩
  · refine ⟨hf_nn, hg_nn, x₀ - 1 / 2, (1 / 2) * ∫ y in (x₀ - 1 / 2)..(R + 1), f y, ?_⟩
    have hx₀_pos : 0 < f x₀ := lt_of_le_of_ne (hf_nn x₀) hx₀_ne.symm
    obtain ⟨hx₀_lo, hx₀_hi⟩ := abs_le.mp (by
      by_contra hgt; push Not at hgt; exact hx₀_ne (hdata.f_eq_zero_of_abs_gt hgt) : |x₀| ≤ R)
    have hIf_pos : 0 < ∫ y in (x₀ - 1 / 2)..(R + 1), f y :=
      integral_pos_of_pos_at hf_cont hf_nn hx₀_pos (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, by positivity, fun t _ ↦ ?_⟩
    have hshift : ∫ x in (t + (x₀ - 1 / 2))..(t + (R + 1)), (1 / 2) * f (x - t) =
        (1 / 2) * ∫ y in (x₀ - 1 / 2)..(R + 1), f y := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right f t (a := t + (x₀ - 1 / 2)) (b := t + (R + 1))]
      simp [add_sub_cancel_left]
    rw [← hshift]; refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul (hf_cont.comp (by fun_prop))).intervalIntegrable _ _)
      ((continuous_freeWave1D_space hf_cont hg_cont t).intervalIntegrable _ _) fun x _ ↦ ?_
    rw [freeWave1D_eq]
    linarith [hf_nn (x + t), intervalIntegral.integral_nonneg (μ := volume)
      (by linarith : x - t ≤ x + t) fun y _ ↦ hg_nn y]
  · refine ⟨hf_nn, hg_nn, x₀ - 1 / 2, (1 / 8) * ∫ y in (x₀ - 1 / 4)..(x₀ + 1 / 4), g y, ?_⟩
    have hx₀_pos : 0 < g x₀ := lt_of_le_of_ne (hg_nn x₀) hx₀_ne.symm
    obtain ⟨hx₀_lo, hx₀_hi⟩ := abs_le.mp (by
      by_contra hgt; push Not at hgt; exact hx₀_ne (hdata.g_eq_zero_of_abs_gt hgt) : |x₀| ≤ R)
    have hIg_pos : 0 < ∫ y in (x₀ - 1 / 4)..(x₀ + 1 / 4), g y :=
      integral_pos_of_pos_at hg_cont hg_nn hx₀_pos (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, by positivity, fun t ht ↦ ?_⟩
    set a₁ : ℝ := t + (x₀ - 1 / 2); set m₁ : ℝ := a₁ + 1 / 4; set b₁ : ℝ := t + (R + 1)
    have hfw_cont := continuous_freeWave1D_space hf_cont hg_cont t
    refine (?_ : (1 / 8) * ∫ y in (x₀ - 1 / 4)..(x₀ + 1 / 4), g y ≤
      ∫ x in a₁..m₁, freeWave1D f g x t).trans
      (integral_sub_left_le (by dsimp [m₁]; linarith) (by dsimp [m₁, a₁, b₁]; linarith)
        hfw_cont.continuousOn fun x _ ↦ by
          rw [freeWave1D_eq]
          linarith [hf_nn (x + t), hf_nn (x - t),
            intervalIntegral.integral_nonneg (μ := volume) (by linarith : x - t ≤ x + t)
              fun y _ ↦ hg_nn y])
    rw [show (1 / 8) * ∫ y in (x₀ - 1 / 4)..(x₀ + 1 / 4), g y =
      ∫ _ in a₁..m₁, ((1 / 2) * ∫ y in (x₀ - 1 / 4)..(x₀ + 1 / 4), g y) by
        simp [m₁, smul_eq_mul]; ring]
    refine intervalIntegral.integral_mono_on (by dsimp [m₁]; linarith)
      (continuous_const.intervalIntegrable _ _) (hfw_cont.intervalIntegrable _ _) fun x hx ↦ ?_
    rw [freeWave1D_eq]
    have hxt_lo : x - t ≤ x₀ - 1 / 4 := by dsimp [m₁, a₁] at hx; linarith [hx.2]
    have hxt_hi : x₀ + 1 / 4 ≤ x + t := by dsimp [a₁] at hx; linarith [hx.1]
    have hsub := (integral_sub_right_le hxt_lo (by linarith) hg_cont.continuousOn
      fun y _ ↦ hg_nn y).trans
      (integral_sub_left_le (by linarith) hxt_hi hg_cont.continuousOn fun y _ ↦ hg_nn y)
    linarith [hf_nn (x + t), hf_nn (x - t)]

/-! ### Forward-strip blow-up functional and classical-solution estimates -/

/-- Weighted forward-strip blow-up functional
$$H(t) = \int_{E_0}^t (t - s) \int_{s + r_1}^{s + r_2} w(x) u(x, s)\,dx\,ds$$
associated with a spatial weight $w$ and strip offsets $[r_1, r_2]$. -/
@[expose] noncomputable def stripFunctional (w : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (E₀ r₁ r₂ t : ℝ) : ℝ :=
  ∫ s in E₀..t, (t - s) * ∫ x in (s + r₁)..(s + r₂), w x * u x s

lemma stripFunctional_def (w : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (E₀ r₁ r₂ t : ℝ) :
    stripFunctional w u E₀ r₁ r₂ t =
      ∫ s in E₀..t, (t - s) * ∫ x in (s + r₁)..(s + r₂), w x * u x s := rfl

private lemma classicalSolution_ux_reg {p a ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution p a ε T f g u) :
    ContinuousOn (Function.uncurry fun y s ↦ deriv (fun z ↦ u z s) y) (univ ×ˢ Ico 0 T) ∧
      ∀ y : ℝ, ∀ s ∈ Ico 0 T, HasDerivAt (fun z ↦ u z s) (deriv (fun z ↦ u z s) y) y := by
  let S : Set (ℝ × ℝ) := univ ×ˢ Ico 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)
  let D₁ := fderivWithin ℝ (Function.uncurry u) S
  have hD₁_c1 : ContDiffOn ℝ 1 D₁ S := hu.contDiffOn_u.fderivWithin hS (by norm_num)
  have hux : ∀ y : ℝ, ∀ s ∈ Ico 0 T, HasDerivAt (fun z ↦ u z s) (D₁ (y, s) (1, 0)) y := fun y s hs ↦
    hasDerivWithinAt_univ.mp (((hu.contDiffOn_u.differentiableOn (by norm_num) (y, s)
      ⟨mem_univ y, hs⟩).hasFDerivWithinAt).comp_hasDerivWithinAt y
      ((TauCeti.hasDerivAt_prodMk_left y s).hasDerivWithinAt)
      (f := fun z : ℝ ↦ (z, s)) fun z _ ↦ ⟨mem_univ z, hs⟩)
  have heq : EqOn (Function.uncurry fun y s ↦ deriv (fun z ↦ u z s) y)
      (fun q ↦ D₁ q (1, 0)) S := fun ⟨y, s⟩ hq ↦ (hux y s hq.2).deriv
  refine ⟨(hD₁_c1.continuousOn.clm_apply continuousOn_const).congr heq, fun y s hs ↦ ?_⟩
  have hd := hux y s hs; rwa [hd.deriv]

private lemma continuous_u_slice {p a ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution p a ε T f g u) {s : ℝ} (hs : s ∈ Ico 0 T) :
    Continuous (fun y ↦ u y s) :=
  continuousOn_univ.mp (hu.contDiffOn_u.continuousOn.comp
    (continuousOn_id.prodMk continuousOn_const) fun y _ ↦ ⟨mem_univ y, hs⟩)

private lemma continuous_ux_slice {p a ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution p a ε T f g u) {s : ℝ} (hs : s ∈ Ico 0 T) :
    Continuous (fun y ↦ deriv (fun z ↦ u z s) y) :=
  continuousOn_univ.mp ((classicalSolution_ux_reg hu).1.comp
    (continuousOn_id.prodMk continuousOn_const) fun y _ ↦ ⟨mem_univ y, hs⟩)

private lemma continuousOn_ux_strip_rpow {u : ℝ → ℝ → ℝ} {E₀ r r₁ r₂ q : ℝ}
    (hux_cont : ContinuousOn (Function.uncurry fun y s ↦ deriv (fun z ↦ u z s) y)
      (univ ×ˢ Icc E₀ r)) (hq : 0 ≤ q) :
    ContinuousOn (fun s ↦ ∫ y in (s + r₁)..(s + r₂),
      (y - s - r₁) * |deriv (fun z ↦ u z s) y| ^ q) (Icc E₀ r) :=
  continuousOn_moving_integral
    (H := fun y s ↦ (y - s - r₁) * |deriv (fun z ↦ u z s) y| ^ q) isCompact_Icc
    (((continuousOn_fst.sub continuousOn_snd).sub continuousOn_const).mul
      (hux_cont.abs.rpow_const fun _ _ ↦ Or.inr hq))
    (continuousOn_id.add continuousOn_const) (continuousOn_id.add continuousOn_const)
    continuousOn_id (fun _ _ _ _ ↦ mem_univ _) (fun _ h ↦ h)

private lemma strip_linear_moment_nonneg {E₀ r r₁ r₂ : ℝ} {ω : ℝ → ℝ}
    (hr : E₀ ≤ r) (hr12 : r₁ ≤ r₂) (hω : ∀ s ∈ Icc E₀ r, 0 ≤ ω s) :
    0 ≤ ∫ s in E₀..r, ω s * ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) :=
  intervalIntegral.integral_nonneg hr fun s hs ↦ mul_nonneg (hω s hs)
    (intervalIntegral.integral_nonneg (by linarith) fun y hy ↦ by linarith [hy.1])

private lemma stripFunctional_holder_rpow {p E₀ r r₁ r₂ c₂ M H_val : ℝ} {ω α : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 1 < p) (hr : E₀ ≤ r) (hr12 : r₁ ≤ r₂) (hc₂ : 0 ≤ c₂)
    (hH_nn : 0 ≤ H_val)
    (hω_cont : ContinuousOn ω (Icc E₀ r)) (hω_nn : ∀ s ∈ Icc E₀ r, 0 ≤ ω s)
    (hα_cont : ContinuousOn α (Icc E₀ r)) (hα_nn : ∀ s ∈ Icc E₀ r, 0 ≤ α s)
    (hux_cont : ContinuousOn (Function.uncurry fun y s ↦ deriv (fun z ↦ u z s) y)
      (univ ×ˢ Icc E₀ r))
    (hH_ibp : H_val ≤ c₂ * ∫ s in E₀..r, ω s * α s *
      ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y|)
    (hM_le : (∫ s in E₀..r, ω s * ∫ y in (s + r₁)..(s + r₂), (y - s - r₁)) ≤ M) :
    H_val ^ p ≤ c₂ ^ p * ((∫ s in E₀..r, ω s * (α s) ^ p *
      ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y| ^ p) *
      M ^ (p - 1)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hholder := iterated_holder_bound (E₀ := E₀) (t := r) (r₁ := r₁) (r₂ := r₂)
    (ω := ω) (α := α) (ψ := fun y s ↦ |deriv (fun z ↦ u z s) y|) hp hr hr12
    hω_cont hω_nn hα_cont hα_nn hux_cont.abs (fun _ _ _ ↦ abs_nonneg _)
  have hJp_nn : 0 ≤ ∫ s in E₀..r, ω s * (α s) ^ p *
      ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y| ^ p :=
    intervalIntegral.integral_nonneg hr fun s hs ↦ mul_nonneg (mul_nonneg (hω_nn s hs)
      (Real.rpow_nonneg (hα_nn s hs) _)) (intervalIntegral.integral_nonneg (by linarith) fun y hy ↦
        mul_nonneg (by linarith [hy.1]) (Real.rpow_nonneg (abs_nonneg _) _))
  have hL1_nn : 0 ≤ ∫ s in E₀..r, ω s * α s *
      ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y| :=
    intervalIntegral.integral_nonneg hr fun s hs ↦ mul_nonneg (mul_nonneg (hω_nn s hs)
      (hα_nn s hs)) (intervalIntegral.integral_nonneg (by linarith) fun y hy ↦
        mul_nonneg (by linarith [hy.1]) (abs_nonneg _))
  exact ((Real.rpow_le_rpow hH_nn hH_ibp hp_pos.le).trans_eq (Real.mul_rpow hc₂ hL1_nn)).trans
    (mul_le_mul_of_nonneg_left (hholder.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (strip_linear_moment_nonneg hr hr12 hω_nn) hM_le (sub_pos.mpr hp).le)
      hJp_nn)) (Real.rpow_nonneg hc₂ _))

private lemma classicalSolution_nonneg_and_split {p a ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution p a ε T f g u) (hε : 0 ≤ ε)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (x : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ u x t ∧ ε * freeWave1D f g x t ≤ u x t ∧
      duhamelWave1D a (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x t ≤ u x t := by
  rw [isClassicalSolution_eq_dAlembert hu x ht]
  have hfw_nn : 0 ≤ freeWave1D f g x t := by
    rw [freeWave1D_eq]; linarith [hf_nn (x + t), hf_nn (x - t), intervalIntegral.integral_nonneg
      (μ := volume) (by linarith [ht.1] : x - t ≤ x + t) fun y _ ↦ hg_nn y]
  have hduh_nn : 0 ≤ duhamelWave1D a (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x t := by
    rw [duhamelWave1D_def]
    exact div_nonneg (intervalIntegral.integral_nonneg ht.1 fun _ hs ↦
      intervalIntegral.integral_nonneg (by linarith [hs.2]) fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (japaneseWeight_nonneg _ _)) zero_le_two
  exact ⟨by nlinarith, by linarith, by nlinarith⟩

private lemma classicalSolution_strip_ibp_le {p a ε R T r₁ : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R) (hu : IsClassicalSolution p a ε T f g u)
    (hr₁ : r₁ ≤ R + 1) {s : ℝ} (hs : s ∈ Ico 0 T) :
    ∫ y in (s + r₁)..(s + (R + 1)), u y s ≤
      ∫ y in (s + r₁)..(s + (R + 1)), (y - s - r₁) * |deriv (fun z ↦ u z s) y| := by
  have hu_cont := continuous_u_slice hu hs; have huxs_cont := continuous_ux_slice hu hs
  have hlin : Continuous (fun y : ℝ ↦ y - s - r₁) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s + r₁) (b := s + (R + 1))
    (f := fun z ↦ (z - s - r₁) * u z s)
    (fun y _ ↦ ((((hasDerivAt_id' y).sub_const (s : ℝ)).sub_const (r₁ : ℝ)).mul
      ((classicalSolution_ux_reg hu).2 y s hs)).congr_deriv (by
        dsimp only [Pi.add_apply, Pi.mul_apply]; ring))
    ((hu_cont.add (hlin.mul huxs_cont)).intervalIntegrable _ _)
  have hadd := intervalIntegral.integral_add (a := s + r₁) (b := s + (R + 1)) (μ := volume)
    (f := fun y ↦ u y s) (g := fun y ↦ (y - s - r₁) * deriv (fun z ↦ u z s) y)
    (hu_cont.intervalIntegrable _ _) ((hlin.mul huxs_cont).intervalIntegrable _ _)
  have hu_right : u (s + (R + 1)) s = 0 := isClassicalSolution_eq_zero_of_abs_ge hp hdata hu hs (by
    rw [abs_of_pos (by linarith [hs.1, hdata.one_le_R] : 0 < s + (R + 1))]; linarith)
  have hbd : (s + (R + 1) - s - r₁) * u (s + (R + 1)) s - (s + r₁ - s - r₁) * u (s + r₁) s = 0 := by
    rw [hu_right]; ring
  rw [show ∫ y in (s + r₁)..(s + (R + 1)), u y s =
      ∫ y in (s + r₁)..(s + (R + 1)), -((y - s - r₁) * deriv (fun z ↦ u z s) y) by
      dsimp only [Pi.add_apply, Pi.mul_apply] at hftc; rw [intervalIntegral.integral_neg]; linarith]
  refine intervalIntegral.integral_mono_on (by linarith)
    ((hlin.mul huxs_cont).neg.intervalIntegrable _ _)
    ((hlin.mul huxs_cont.abs).intervalIntegrable _ _) fun y hy ↦ by
      nlinarith [hy.1, neg_le_abs (deriv (fun z ↦ u z s) y)]

private lemma classicalSolution_duhamel_strip_ge
    {p a ε R T r₁ r : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R) (hu : IsClassicalSolution p a ε T f g u)
    (hε : 0 ≤ ε) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hr₁_lo : -R - 1 / 2 ≤ r₁) (hr₁_hi : r₁ ≤ R + 1) (hr_mem : r ∈ Ico (2 * R + 2) T) :
    (2 ^ (-|a|) / (2 * r)) *
      (∫ s in (2 * R + 2)..r, (r - s) * s ^ (-a) *
        ∫ y in (s + r₁)..(s + (R + 1)), (y - s - r₁) * |deriv (fun z ↦ u z s) y| ^ p) ≤
      ∫ x in (r + r₁)..(r + (R + 1)), u x r := by
  have hR1 : 1 ≤ R := hdata.one_le_R; set E₀ : ℝ := 2 * R + 2; set r₂ : ℝ := R + 1
  have hE₀_pos : 0 < E₀ := by dsimp [E₀]; linarith
  have hr_pos : 0 < r := hE₀_pos.trans_le hr_mem.1
  have hr0 : r ∈ Ico 0 T := ⟨hE₀_pos.le.trans hr_mem.1, hr_mem.2⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp
  obtain ⟨hux_cont, _⟩ := classicalSolution_ux_reg hu
  let K : ℝ → ℝ → ℝ := fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p * japaneseWeight (-a) y
  have hjw_cont : Continuous (japaneseWeight (-a)) := continuous_japaneseWeight_neg a
  have hK_cont : ContinuousOn (Function.uncurry K) (univ ×ˢ Icc 0 r) :=
    ((hux_cont.mono (prod_mono Subset.rfl (Icc_subset_Ico_right hr_mem.2))).abs.rpow_const
      fun _ _ ↦ Or.inr hp_pos.le).mul (hjw_cont.comp continuous_fst).continuousOn
  have hK_nn : ∀ y s, 0 ≤ K y s := fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (japaneseWeight_nonneg _ _)
  let G : ℝ → ℝ → ℝ := fun x s ↦ ∫ y in (x - r + s)..(x + r - s), K y s
  have hG_cont : ContinuousOn (Function.uncurry G) (Icc (r + r₁) (r + r₂) ×ˢ Icc 0 r) :=
    continuousOn_moving_integral (H := K) (isCompact_Icc.prod isCompact_Icc) hK_cont
      ((continuousOn_fst.sub continuousOn_const).add continuousOn_snd)
      ((continuousOn_fst.add continuousOn_const).sub continuousOn_snd)
      continuousOn_snd (fun _ _ _ _ ↦ mem_univ _) (fun _ hq ↦ hq.2)
  have hduh_cont : ContinuousOn
      (fun x ↦ duhamelWave1D a (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x r)
      (Icc (r + r₁) (r + r₂)) :=
    ((continuousOn_integral_rect hr_pos.le hG_cont).div_const 2).congr fun _ _ ↦ by
      rw [duhamelWave1D_def]
  have hstep_u : (∫ x in (r + r₁)..(r + r₂),
      duhamelWave1D a (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x r) ≤
      ∫ x in (r + r₁)..(r + r₂), u x r :=
    intervalIntegral.integral_mono_on (by linarith)
      (hduh_cont.intervalIntegrable_of_Icc (by linarith))
      ((continuous_u_slice hu hr0).intervalIntegrable _ _) fun x _ ↦
      (classicalSolution_nonneg_and_split hu hε hf_nn hg_nn x hr0).2.2
  have hswap : (∫ x in (r + r₁)..(r + r₂),
      duhamelWave1D a (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x r) =
      (1 / 2) * ∫ s in (0 : ℝ)..r, ∫ x in (r + r₁)..(r + r₂), G x s := by
    have heq : (∫ x in (r + r₁)..(r + r₂),
        duhamelWave1D a (fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) x r) =
        (1 / 2) * ∫ x in (r + r₁)..(r + r₂), ∫ s in (0 : ℝ)..r, G x s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by rw [duhamelWave1D_def]; dsimp [G, K]; ring
    rw [heq, intervalIntegral_swap_rect (by linarith) hr_pos.le hG_cont]
  have hGs_cont : ContinuousOn (fun s ↦ ∫ x in (r + r₁)..(r + r₂), G x s) (Icc 0 r) :=
    continuousOn_integral_rect (by linarith : r + r₁ ≤ r + r₂)
      (hG_cont.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩)
  have htrunc := integral_sub_right_le hE₀_pos.le hr_mem.1 hGs_cont fun s hs ↦
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
      intervalIntegral.integral_nonneg (by linarith [hs.2, hr_mem.1]) fun y _ ↦ hK_nn y s
  have hslice_ge : ∀ s ∈ Icc E₀ r,
      2 ^ (-|a|) * (((r - s) / r) * (s ^ (-a) *
        ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y| ^ p)) ≤
        ∫ x in (r + r₁)..(r + r₂), G x s := by
    intro s hs; have hs_mem : s ∈ Ico 0 T := ⟨hE₀_pos.le.trans hs.1, hs.2.trans_lt hr_mem.2⟩
    have hlin_s : Continuous (fun y : ℝ ↦ y - s - r₁) := by fun_prop
    have huxp_s : Continuous (fun y : ℝ ↦ |deriv (fun z ↦ u z s) y| ^ p) :=
      (continuous_ux_slice hu hs_mem).abs.rpow_const fun _ ↦ Or.inr hp_pos.le
    have hKs_cont : Continuous (fun y ↦ K y s) := huxp_s.mul hjw_cont
    have htri := duhamel_triangle_strip_ge (r₁ := r₁) (r₂ := r₂) (t := r) (s := s)
      hKs_cont (fun y ↦ hK_nn y s) (by linarith) hr_pos
      (by dsimp [r₂, E₀] at hr_mem ⊢; linarith [hr_mem.1]) ⟨hE₀_pos.le.trans hs.1, hs.2⟩
    have hwt_strip : 2 ^ (-|a|) * (s ^ (-a) *
        ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y| ^ p) ≤
        ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * K y s := by
      rw [← intervalIntegral.integral_const_mul (s ^ (-a)),
        ← intervalIntegral.integral_const_mul (2 ^ (-|a|))]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul (continuous_const.mul (hlin_s.mul huxp_s))).intervalIntegrable _ _)
        ((hlin_s.mul hKs_cont).intervalIntegrable _ _) fun y hy ↦ ?_
      have hjw_bd := (japaneseWeight_strip_bounds (-a) hR1 hr₁_lo (le_refl r₂) hs.1 hy).1
      rw [abs_neg] at hjw_bd
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hjw_bd
        (mul_nonneg (by linarith [hy.1] : 0 ≤ y - s - r₁)
          (Real.rpow_nonneg (abs_nonneg _) _))).trans_eq (by dsimp [K]; ring))
    exact (le_of_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hwt_strip (div_nonneg (by linarith [hs.2]) hr_pos.le)).trans htri)
  have hint_E₀ : (2 ^ (-|a|) / r) * (∫ s in E₀..r, (r - s) * s ^ (-a) *
      ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y| ^ p) ≤
      ∫ s in E₀..r, ∫ x in (r + r₁)..(r + r₂), G x s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hr_mem.1
      ((continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).mul
        ((continuousOn_id (s := Icc E₀ r)).rpow_const fun _ hs ↦
          Or.inl (hE₀_pos.trans_le hs.1).ne')).mul (continuousOn_ux_strip_rpow (r₁ := r₁) (r₂ := r₂)
          (hux_cont.mono (prod_mono Subset.rfl (Icc_subset_Ico hE₀_pos.le hr_mem.2)))
          hp_pos.le))).intervalIntegrable_of_Icc hr_mem.1)
      ((hGs_cont.mono (Icc_subset_Icc_left hE₀_pos.le)).intervalIntegrable_of_Icc hr_mem.1)
      fun s hs ↦ (le_of_eq (by field_simp [hr_pos.ne'])).trans (hslice_ge s hs)
  have h12 := mul_le_mul_of_nonneg_left (hint_E₀.trans htrunc) (by positivity : (0 : ℝ) ≤ 1 / 2)
  exact (le_of_eq (by field_simp [hr_pos.ne'])).trans ((h12.trans_eq hswap.symm).trans hstep_u)

private lemma stripFunctional_setup_and_ibp
    {p a ε R T r₁ C₀ c₁ c₂ : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {w σ : ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R) (hu : IsClassicalSolution p a ε T f g u)
    (hε : 0 ≤ ε) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hr₁_lo : -R - 1 / 2 ≤ r₁) (hr₁_hi : r₁ + 3 / 2 ≤ R + 1)
    (hfw_strip : ∀ t : ℝ, 2 * R + 2 ≤ t → C₀ ≤ ∫ x in (t + r₁)..(t + (R + 1)), freeWave1D f g x t)
    (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x)
    (hσ_cont : ContinuousOn σ (Ici (2 * R + 2))) (hσ_nn : ∀ s ≥ 2 * R + 2, 0 ≤ σ s)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hw_bounds : ∀ s ≥ 2 * R + 2, ∀ x ∈ Icc (s + r₁) (s + (R + 1)),
      c₁ * σ s ≤ w x ∧ w x ≤ c₂ * σ s) :
    let E₀ := 2 * R + 2; let r₂ := R + 1
    let h : ℝ → ℝ := fun r ↦ ∫ x in (r + r₁)..(r + r₂), w x * u x r
    let H : ℝ → ℝ := stripFunctional w u E₀ r₁ r₂
    ContinuousOn h (Ico E₀ T) ∧ ContinuousOn H (Ico E₀ T) ∧
      (∀ r ∈ Ico E₀ T, 0 ≤ h r) ∧ (∀ t ∈ Ico E₀ T, 0 ≤ H t) ∧
      (∀ t ∈ Ico E₀ T, H t = ∫ s in E₀..t, ∫ r in E₀..s, h r) ∧
      (∀ r ∈ Ico E₀ T, c₁ * C₀ * ε * σ r ≤ h r) ∧
      (∀ r ∈ Ico E₀ T, H r ≤ c₂ * ∫ s in E₀..r, (r - s) * σ s *
        ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y|) ∧
      (∀ r ∈ Ico E₀ T, c₁ * σ r * ((2 ^ (-|a|) / (2 * r)) *
        ∫ s in E₀..r, (r - s) * s ^ (-a) *
          ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y| ^ p) ≤ h r) := by
  have hR1 : 1 ≤ R := hdata.one_le_R; set E₀ : ℝ := 2 * R + 2; set r₂ : ℝ := R + 1
  have hE₀_pos : 0 < E₀ := by dsimp [E₀]; linarith
  have hr₁_le : r₁ ≤ r₂ := by dsimp [r₂]; linarith
  let h : ℝ → ℝ := fun r ↦ ∫ x in (r + r₁)..(r + r₂), w x * u x r
  let H : ℝ → ℝ := stripFunctional w u E₀ r₁ r₂
  have hh_cont : ContinuousOn h (Ico E₀ T) := continuousOn_Ico_of_Icc_mid fun t ht ↦
    (continuousOn_moving_integral (H := fun x r ↦ w x * u x r) (a := fun r ↦ r + r₁)
      (b := fun r ↦ r + r₂) isCompact_Icc
      ((((hw_cont.comp continuous_fst).continuousOn).mul (hu.contDiffOn_u.continuousOn.mono
        (prod_mono Subset.rfl (Ico_subset_Ico_left hE₀_pos.le)))).mono
        (prod_mono Subset.rfl (fun _ (hr : _ ∈ Icc E₀ ((t + T) / 2)) ↦
          ⟨hr.1, by linarith [hr.2, ht.2]⟩)))
      (continuousOn_id.add continuousOn_const) (continuousOn_id.add continuousOn_const)
      continuousOn_id (fun _ _ _ _ ↦ mem_univ _) (fun _ hr ↦ hr)).congr fun _ _ ↦ rfl
  have hH_cont : ContinuousOn H (Ico E₀ T) := continuousOn_Ico_of_Icc_mid fun t ht ↦
    (continuousOn_moving_integral (H := fun s τ ↦ (τ - s) * h s) (a := fun _ ↦ E₀)
      (b := fun τ ↦ τ) isCompact_Icc
      ((continuousOn_snd.sub continuousOn_fst).mul
        ((hh_cont.mono (fun _ (hr : _ ∈ Icc E₀ ((t + T) / 2)) ↦
          ⟨hr.1, by linarith [hr.2, ht.2]⟩)).comp continuousOn_fst fun _ hq ↦ hq.1))
      continuousOn_const continuousOn_id continuousOn_id
      (fun _ hτ _ hθ ↦ ⟨by nlinarith [hθ.1, hθ.2, hτ.1, hτ.2],
        by nlinarith [hθ.1, hθ.2, hτ.1, hτ.2]⟩) (fun _ hr ↦ hr)).congr fun _ _ ↦ rfl
  have hh_nn : ∀ r ∈ Ico E₀ T, 0 ≤ h r := fun _ hr ↦ intervalIntegral.integral_nonneg (by linarith)
    fun x _ ↦ mul_nonneg (hw_nn x)
      (classicalSolution_nonneg_and_split hu hε hf_nn hg_nn x ⟨hE₀_pos.le.trans hr.1, hr.2⟩).1
  have hH_nn : ∀ t ∈ Ico E₀ T, 0 ≤ H t := fun _ ht ↦ intervalIntegral.integral_nonneg ht.1
    fun s hs ↦ mul_nonneg (by linarith [hs.2]) (hh_nn s ⟨hs.1, hs.2.trans_lt ht.2⟩)
  have hH_dbl : ∀ t ∈ Ico E₀ T, H t = ∫ s in E₀..t, ∫ r in E₀..s, h r := fun _ ht ↦
    integral_sub_mul_eq_double_integral ht.1 (hh_cont.mono (Icc_subset_Ico_right ht.2))
  have hh_strip_lo : ∀ r ∈ Ico E₀ T, (c₁ * σ r) * ∫ x in (r + r₁)..(r + r₂), u x r ≤ h r := by
    intro r hr; have hr0 : r ∈ Ico 0 T := ⟨hE₀_pos.le.trans hr.1, hr.2⟩
    have hu_cont := continuous_u_slice hu hr0; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul hu_cont).intervalIntegrable _ _)
      ((hw_cont.mul hu_cont).intervalIntegrable _ _) fun x hx ↦
      mul_le_mul_of_nonneg_right (hw_bounds r hr.1 x hx).1
        (classicalSolution_nonneg_and_split hu hε hf_nn hg_nn x hr0).1
  have hh_lin : ∀ r ∈ Ico E₀ T, c₁ * C₀ * ε * σ r ≤ h r := fun r hr ↦ by
    have hr0 : r ∈ Ico 0 T := ⟨hE₀_pos.le.trans hr.1, hr.2⟩
    have h2 : ε * C₀ ≤ ∫ x in (r + r₁)..(r + r₂), u x r :=
      ((mul_le_mul_of_nonneg_left (hfw_strip r hr.1) hε).trans_eq
        (intervalIntegral.integral_const_mul ε _).symm).trans
        (intervalIntegral.integral_mono_on (by linarith)
          ((continuous_const.mul (continuous_freeWave1D_space hdata.contDiff_f.continuous
            hdata.contDiff_g.continuous r)).intervalIntegrable _ _)
          ((continuous_u_slice hu hr0).intervalIntegrable _ _) fun x _ ↦
          (classicalSolution_nonneg_and_split hu hε hf_nn hg_nn x hr0).2.1)
    linarith [hh_strip_lo r hr, mul_le_mul_of_nonneg_left h2 (mul_nonneg hc₁.le (hσ_nn r hr.1)),
      show c₁ * C₀ * ε * σ r = c₁ * σ r * (ε * C₀) by ring]
  have hH_ibp : ∀ r ∈ Ico E₀ T, H r ≤ c₂ * ∫ s in E₀..r, (r - s) * σ s *
      ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y| := fun r hr ↦ by
    dsimp [H, stripFunctional]; rw [← intervalIntegral.integral_const_mul]
    have hI1' : ContinuousOn
        (fun s ↦ ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y|)
        (Icc E₀ r) :=
      (continuousOn_ux_strip_rpow (r₁ := r₁) (r₂ := r₂)
        ((classicalSolution_ux_reg hu).1.mono
          (prod_mono Subset.rfl (Icc_subset_Ico hE₀_pos.le hr.2))) zero_le_one).congr
        fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by simp only [Real.rpow_one]
    refine intervalIntegral.integral_mono_on hr.1
      (((continuousOn_const.sub continuousOn_id).mul
        (hh_cont.mono (Icc_subset_Ico_right hr.2))).intervalIntegrable_of_Icc hr.1)
      ((continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).mul
        (hσ_cont.mono Icc_subset_Ici_self)).mul hI1')).intervalIntegrable_of_Icc hr.1) fun s hs ↦ ?_
    have hs0 : s ∈ Ico 0 T := ⟨hE₀_pos.le.trans hs.1, hs.2.trans_lt hr.2⟩
    have hu_cont := continuous_u_slice hu hs0
    have hwt_up : ∫ x in (s + r₁)..(s + r₂), w x * u x s ≤
        (c₂ * σ s) * ∫ x in (s + r₁)..(s + r₂), u x s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by linarith)
        ((hw_cont.mul hu_cont).intervalIntegrable _ _)
        ((continuous_const.mul hu_cont).intervalIntegrable _ _) fun x hx ↦
        mul_le_mul_of_nonneg_right (hw_bounds s hs.1 x hx).2
          (classicalSolution_nonneg_and_split hu hε hf_nn hg_nn x hs0).1
    exact (mul_le_mul_of_nonneg_left (hwt_up.trans (mul_le_mul_of_nonneg_left
      (classicalSolution_strip_ibp_le hp hdata hu hr₁_le hs0) (mul_nonneg hc₂.le (hσ_nn s hs.1))))
      (by linarith [hs.2] : 0 ≤ r - s)).trans_eq (by ring)
  exact ⟨hh_cont, hH_cont, hh_nn, hH_nn, hH_dbl, hh_lin, hH_ibp, fun r hr ↦
    (mul_le_mul_of_nonneg_left
      (classicalSolution_duhamel_strip_ge hp hdata hu hε hf_nn hg_nn hr₁_lo hr₁_le hr)
      (mul_nonneg hc₁.le (hσ_nn r hr.1))).trans (hh_strip_lo r hr)⟩

/-! ### Theorem 2.1 and Remark 2.1: Subcritical and critical blow-up bounds -/

/-- Subcritical blow-up theorem (`\label{thm1}`, `\eqref{T1}_1`): for $p > 1$, $a < 1$, and
compactly supported nonnegative nontrivial initial data $(f, g)$ satisfying either `\eqref{fg1}` or
`\eqref{fg2}`, there exist $C > 0$ and $\varepsilon_1 > 0$ independent of $\varepsilon$ such that
no classical $C^2$ solution exists on $\mathbb{R} \times [0, T)$ when
$0 < \varepsilon \le \varepsilon_1$ and $T > C \varepsilon^{-(p-1)/(1-a)}$. -/
theorem thm1_blowup_subcritical {p a R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (ha : a < 1) (hdata : HasCompactInitialData f g R)
    (hfg : ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, f x₀ ≠ 0)) ∨
      ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, g x₀ ≠ 0))) :
    ∃ C > 0, ∃ ε₁ > 0, ∀ ε T : ℝ, 0 < ε → ε ≤ ε₁ →
      C * ε ^ (-(p - 1) / (1 - a)) < T →
      ¬ ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p a ε T f g u := by
  obtain ⟨hf_nn, hg_nn, r₁, C₀, hr₁_lo, hr₁_hi, hC₀_pos, hfw_strip⟩ :=
    exists_strip_freeWave1D_lower_bound hdata hfg
  have hR1 : 1 ≤ R := hdata.one_le_R
  set E₀ : ℝ := 2 * R + 2; set r₂ : ℝ := R + 1; set R₁ : ℝ := (r₂ - r₁) / 2
  have hE₀_pos : 0 < E₀ := by dsimp [E₀]; linarith
  have hR₁_pos : 0 < R₁ := by dsimp [R₁, r₂]; linarith
  set D₅ : ℝ := 2 ^ (-|a / p|); set D₆ : ℝ := 2 ^ |a / p|; set D₈ : ℝ := 2 ^ (-|a|)
  have hD₅_pos : 0 < D₅ := (by positivity); have hD₆_pos : 0 < D₆ := (by positivity)
  have hD₈_pos : 0 < D₈ := (by positivity); have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp; have h1a_pos : 0 < 1 - a := sub_pos.mpr ha
  have h1ap_pos : 0 < 1 - a / p := by
    have : a / p < 1 := (div_lt_one hp_pos).mpr (ha.trans hp); linarith
  have h2ap_pos : 0 < 2 - a / p := by linarith
  set D_lin : ℝ := D₅ * C₀ * (1 - (1 / 2 : ℝ) ^ (1 - a / p)) * (1 - (1 / 2 : ℝ) ^ (2 - a / p)) /
    ((1 - a / p) * (2 - a / p))
  have h12_1 : 0 < 1 - (1 / 2 : ℝ) ^ (1 - a / p) :=
    sub_pos.mpr (Real.rpow_lt_one (by positivity) (by norm_num) h1ap_pos)
  have h12_2 : 0 < 1 - (1 / 2 : ℝ) ^ (2 - a / p) :=
    sub_pos.mpr (Real.rpow_lt_one (by positivity) (by norm_num) h2ap_pos)
  have hD_lin_pos : 0 < D_lin := by dsimp [D_lin]; positivity
  set D₉ : ℝ := (D₅ * D₈ / 2) * D₆ ^ (-p) * R₁ ^ (-2 * (p - 1))
  have hD₉_pos : 0 < D₉ := by dsimp [D₉]; positivity
  set C_sub : ℝ := (lem1Const D₉ p a * D_lin⁻¹) ^ ((p - 1) / (1 - a))
  have hC_sub_pos : 0 < C_sub :=
    Real.rpow_pos_of_pos (mul_pos (lem1Const_pos ha hp hD₉_pos) (inv_pos.mpr hD_lin_pos)) _
  set ε₁ : ℝ := (C_sub / (16 * E₀)) ^ ((1 - a) / (p - 1))
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  refine ⟨C_sub, hC_sub_pos, ε₁, hε₁_pos, fun ε T hε hε_le hT_gt ⟨u, hu⟩ ↦ ?_⟩
  have h8_lt : 8 * E₀ < C_sub * ε ^ (-(p - 1) / (1 - a)) := by
    have hε₁' : ε₁ = (C_sub / (16 * E₀)) ^ (1 / ((p - 1) / (1 - a))) := by
      dsimp [ε₁]; congr 1; field_simp [hp1_pos.ne', h1a_pos.ne']
    have hle := rpow_threshold_le_of_le_eps1 hC_sub_pos (by positivity : 0 < 16 * E₀)
      (div_pos hp1_pos h1a_pos) hε (hε₁' ▸ hε_le)
    rw [show -(p - 1) / (1 - a) = -((p - 1) / (1 - a)) by ring]; linarith
  have hjw_cont : Continuous (japaneseWeight (-a / p)) := by
    simpa only [neg_div] using continuous_japaneseWeight_neg (a / p)
  have hσ_cont : ContinuousOn (fun s : ℝ ↦ s ^ (-a / p)) (Ici E₀) :=
    (continuousOn_id (s := Ici E₀)).rpow_const fun s hs ↦ Or.inl (hE₀_pos.trans_le hs).ne'
  obtain ⟨hh_cont, hH_cont, hh_nn, hH_nn, hH_dbl, hh_lin, hH_ibp, hh_duh⟩ :=
    stripFunctional_setup_and_ibp hp hdata hu hε.le hf_nn hg_nn hr₁_lo hr₁_hi hfw_strip
      hjw_cont (fun _ ↦ japaneseWeight_nonneg _ _) hσ_cont
      (fun s hs ↦ Real.rpow_nonneg (hE₀_pos.trans_le hs).le _) hD₅_pos hD₆_pos
      (fun s hs x hx ↦ by
        have hb := japaneseWeight_strip_bounds (-a / p) hR1 hr₁_lo (le_refl r₂) hs hx
        rwa [(show |-a / p| = |a / p| by rw [neg_div, abs_neg])] at hb)
  let h : ℝ → ℝ := fun r ↦ ∫ x in (r + r₁)..(r + r₂), japaneseWeight (-a / p) x * u x r
  let H : ℝ → ℝ := stripFunctional (japaneseWeight (-a / p)) u E₀ r₁ r₂
  have hH1 : ∀ t ∈ Ico (4 * E₀) T, D_lin * ε * t ^ (2 - a / p) ≤ H t := by
    intro t ht; have ht_E₀ : E₀ ≤ t := (by linarith [ht.1])
    have ht_pos : 0 < t := (by linarith [ht.1])
    have hspow_cont : ContinuousOn (fun r : ℝ ↦ r ^ (-a / p)) (Icc E₀ t) :=
      hσ_cont.mono fun _ hr ↦ hr.1
    have h1 := double_integral_mono_lower le_rfl ht_E₀
      (hh_cont.mono (Icc_subset_Ico_right ht.2)) (continuousOn_const.mul hspow_cont)
      (fun r hr ↦ hh_nn r ⟨hr.1, hr.2.trans_lt ht.2⟩)
      (fun r hr ↦ hh_lin r ⟨hr.1, hr.2.trans_lt ht.2⟩)
    have hdyad := double_integral_dyadic_lower ht.1 hE₀_pos.le hspow_cont
      (fun r hr ↦ Real.rpow_nonneg (hE₀_pos.trans_le hr.1).le _)
    rw [← hH_dbl t ⟨ht_E₀, ht.2⟩] at h1
    have hinner : ∀ s ∈ Icc (t / 2) t,
        ((1 - (1 / 2) ^ (1 - a / p)) / (1 - a / p)) * s ^ (1 - a / p) ≤
          ∫ r in (s / 2)..s, r ^ (-a / p) := fun s hs ↦ by
      have h := integral_rpow_half_to_self (by linarith [hs.1] : 0 < s) h1ap_pos
      rw [show 1 - a / p - 1 = -a / p by ring] at h; exact h.ge
    have hspow1_cont : ContinuousOn (fun s : ℝ ↦ s ^ (1 - a / p)) (Icc (t / 2) t) :=
      (continuousOn_id (s := Icc (t / 2) t)).rpow_const fun s hs ↦
        Or.inl (by linarith [hs.1] : 0 < s).ne'
    have hmono_out := intervalIntegral.integral_mono_on (by linarith : t / 2 ≤ t)
      (((continuousOn_const (c := (1 - (1 / 2) ^ (1 - a / p)) / (1 - a / p))).mul
        hspow1_cont).intervalIntegrable_of_Icc (μ := volume) (by linarith : t / 2 ≤ t))
      ((continuousOn_dyadic_integral ht.1 hE₀_pos.le hspow_cont).intervalIntegrable_of_Icc
        (μ := volume) (by linarith : t / 2 ≤ t)) hinner
    have hd2 := integral_rpow_half_to_self ht_pos h2ap_pos
    rw [show 2 - a / p - 1 = 1 - a / p by ring] at hd2
    dsimp only [Pi.mul_apply] at hmono_out
    rw [intervalIntegral.integral_const_mul, hd2] at hmono_out
    have hmul_const : D_lin * ε * t ^ (2 - a / p) ≤
        ∫ s in E₀..t, ∫ r in E₀..s, (D₅ * C₀ * ε) * r ^ (-a / p) := by
      rw [show D_lin * ε * t ^ (2 - a / p) = D₅ * C₀ * ε *
          (((1 - (1 / 2) ^ (1 - a / p)) / (1 - a / p)) *
            (((1 - (1 / 2) ^ (2 - a / p)) / (2 - a / p)) * t ^ (2 - a / p))) by
          dsimp [D_lin]; field_simp [h1ap_pos.ne', h2ap_pos.ne'],
        double_integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hmono_out.trans hdyad) (by positivity)
    dsimp only [Pi.mul_apply] at h1; dsimp [H, E₀, r₂]; linarith
  have hH2 : ∀ t ∈ Ico (4 * E₀) T,
      D₉ * ∫ s in (4 * E₀)..t, ∫ r in (4 * E₀)..s, r ^ (1 - 2 * p - a / p) * |H r| ^ p ≤ H t := by
    intro t ht; have ht_E₀ : E₀ ≤ t := by linarith [ht.1]
    have hh_nl : ∀ r ∈ Ico E₀ T, D₉ * (r ^ (1 - 2 * p - a / p) * |H r| ^ p) ≤ h r := by
      intro r hr; have hr_pos : 0 < r := hE₀_pos.trans_le hr.1
      rw [abs_of_nonneg (hH_nn r hr)]
      set Jp : ℝ := ∫ s in E₀..r, (r - s) * s ^ (-a) *
        ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y| ^ p
      have hHp0 := stripFunctional_holder_rpow (E₀ := E₀) (r := r) (r₁ := r₁) (r₂ := r₂)
        (ω := fun s ↦ r - s) (α := fun s ↦ s ^ (-a / p)) (u := u)
        hp hr.1 (by dsimp [r₂]; linarith) hD₆_pos.le (hH_nn r hr)
        (continuousOn_const.sub continuousOn_id) (fun _ hs ↦ by linarith [hs.2])
        (hσ_cont.mono fun _ hs ↦ hs.1)
        (fun s hs ↦ Real.rpow_nonneg (hE₀_pos.trans_le hs.1).le _)
        ((classicalSolution_ux_reg hu).1.mono
          (prod_mono Subset.rfl (Icc_subset_Ico hE₀_pos.le hr.2)))
        (hH_ibp r hr) (integral_linear_moment_strip_le hr.1 hE₀_pos.le rfl)
      rw [(show (∫ s in E₀..r, (r - s) * (s ^ (-a / p)) ^ p *
          ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y| ^ p) = Jp from
        intervalIntegral.integral_congr fun _ hs ↦ by
          rw [uIcc_of_le hr.1] at hs; rw [← Real.rpow_mul (hE₀_pos.trans_le hs.1).le,
            (by field_simp [hp_pos.ne'] : (-a / p) * p = -a)])] at hHp0
      have hpow_alg : D₉ * (r ^ (1 - 2 * p - a / p) *
          (D₆ ^ p * (Jp * (r ^ 2 * R₁ ^ 2) ^ (p - 1)))) =
          D₅ * r ^ (-a / p) * ((D₈ / (2 * r)) * Jp) := by
        rw [Real.mul_rpow (sq_nonneg r) (sq_nonneg R₁), ← Real.rpow_natCast,
          ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hR₁_pos.le,
          show ((2 : ℕ) : ℝ) = 2 by norm_num]
        have hD6 : D₆ ^ (-p) * D₆ ^ p = 1 := by
          rw [← Real.rpow_add hD₆_pos, neg_add_cancel, Real.rpow_zero]
        have hR1_c : R₁ ^ (-2 * (p - 1)) * R₁ ^ (2 * (p - 1)) = 1 := by
          rw [← Real.rpow_add hR₁_pos, show -2 * (p - 1) + 2 * (p - 1) = 0 by ring, Real.rpow_zero]
        have hr_c : r ^ (1 - 2 * p - a / p) * r ^ (2 * (p - 1)) = r ^ (-a / p) * r⁻¹ := by
          rw [← Real.rpow_add hr_pos, ← Real.rpow_neg_one, ← Real.rpow_add hr_pos]; congr 1; ring
        dsimp [D₉]
        rw [show (D₅ * D₈ / 2) * D₆ ^ (-p) * R₁ ^ (-2 * (p - 1)) *
            (r ^ (1 - 2 * p - a / p) * (D₆ ^ p * (Jp * (r ^ (2 * (p - 1)) * R₁ ^ (2 * (p - 1)))))) =
            (D₅ * D₈ / 2) * (D₆ ^ (-p) * D₆ ^ p) * (R₁ ^ (-2 * (p - 1)) * R₁ ^ (2 * (p - 1))) *
              (r ^ (1 - 2 * p - a / p) * r ^ (2 * (p - 1))) * Jp by ring,
          hD6, hR1_c, hr_c]; field_simp [hr_pos.ne']
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hHp0 (Real.rpow_nonneg hr_pos.le _)) hD₉_pos.le).trans
        ((le_of_eq hpow_alg).trans (hh_duh r hr))
    have hrpow_cont : ContinuousOn (fun r : ℝ ↦ r ^ (1 - 2 * p - a / p) * |H r| ^ p)
        (Icc (4 * E₀) t) :=
      ((continuousOn_id (s := Icc (4 * E₀) t)).rpow_const fun r hr ↦
        Or.inl (by linarith [hr.1] : 0 < r).ne').mul
        (((hH_cont.mono (Icc_subset_Ico (by linarith) ht.2)).abs).rpow_const fun _ _ ↦
          Or.inr hp_pos.le)
    have h2 := double_integral_mono_lower (by linarith : E₀ ≤ 4 * E₀) ht.1
      (hh_cont.mono (Icc_subset_Ico_right ht.2)) (continuousOn_const.mul hrpow_cont)
      (fun r hr ↦ hh_nn r ⟨hr.1, hr.2.trans_lt ht.2⟩)
      (fun r hr ↦ hh_nl r ⟨by linarith [hr.1], hr.2.trans_lt ht.2⟩)
    simp only [Pi.mul_apply] at h2
    rw [← hH_dbl t ⟨ht_E₀, ht.2⟩, double_integral_const_mul] at h2
    dsimp [H, E₀, r₂]; exact h2
  have h1 : (lem1Const D₉ p a * (D_lin * ε)⁻¹) ^ ((p - 1) / (1 - a)) =
      C_sub * ε ^ (-(p - 1) / (1 - a)) := by
    rw [mul_inv, ← mul_assoc, rpow_mul_inv_eq
      (mul_nonneg (lem1Const_pos ha hp hD₉_pos).le (inv_nonneg.mpr hD_lin_pos.le)) hε]
    dsimp [C_sub]; rw [neg_div]
  have hT_le := lem1_subcritical_blowup_of_gt ha hp (by positivity : 0 < D_lin * ε) hD₉_pos
    (by positivity : 0 < 4 * E₀)
    (hH_cont.mono (Ico_subset_Ico_left (by linarith))) hH1 hH2 (by rw [h1]; linarith [h8_lt])
  rw [h1] at hT_le; linarith

/-- Critical blow-up theorem (`\label{thm1}`, `\eqref{T1}_2`): for $p > 1$, $a = 1$, and compactly
supported nonnegative nontrivial initial data $(f, g)$ satisfying either `\eqref{fg1}` or
`\eqref{fg2}`, there exist $C > 0$ and $\varepsilon_1 > 0$ independent of $\varepsilon$ such that
no classical $C^2$ solution exists on $\mathbb{R} \times [0, T)$ when
$0 < \varepsilon \le \varepsilon_1$ and $T > \exp(C \varepsilon^{-(p-1)})$. -/
theorem thm1_blowup_critical {p R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R)
    (hfg : ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, f x₀ ≠ 0)) ∨
      ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, g x₀ ≠ 0))) :
    ∃ C > 0, ∃ ε₁ > 0, ∀ ε T : ℝ, 0 < ε → ε ≤ ε₁ →
      Real.exp (C * ε ^ (-(p - 1))) < T →
      ¬ ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p 1 ε T f g u := by
  obtain ⟨hf_nn, hg_nn, r₁, C₀, hr₁_lo, hr₁_hi, hC₀_pos, hfw_strip⟩ :=
    exists_strip_freeWave1D_lower_bound hdata hfg
  have hR1 : 1 ≤ R := hdata.one_le_R
  set E₀ : ℝ := 2 * R + 2; set r₂ : ℝ := R + 1
  set R₁ : ℝ := (r₂ - r₁) / 2; set R_crit : ℝ := 2 * E₀
  have hE₀_pos : 0 < E₀ := by dsimp [E₀]; linarith
  have hE₀_ge : 4 ≤ E₀ := by dsimp [E₀]; linarith
  have hR₁_pos : 0 < R₁ := by dsimp [R₁, r₂]; linarith
  have hR_crit_gt : 1 < R_crit := by dsimp [R_crit]; linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp; have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  set D₁₁ : ℝ := 2 ^ (-(2 * p + 2)) * R₁ ^ (-2 * (p - 1))
  have hD₁₁_pos : 0 < D₁₁ := by dsimp [D₁₁]; positivity
  set C_crit : ℝ := ((C₀ / 4)⁻¹ * lem3Const D₁₁ p 1 0) ^ (p - 1)
  have hC_crit_pos : 0 < C_crit :=
    Real.rpow_pos_of_pos (mul_pos (by positivity) (lem3Const_pos hp hD₁₁_pos (by linarith))) _
  set L_inf : ℝ := 2 * Real.log (R_crit * slicingLimitConst)
  have hRinf_gt : 1 < R_crit * slicingLimitConst := by have := one_lt_slicingLimitConst; nlinarith
  have hL_inf_pos : 0 < L_inf := mul_pos two_pos (Real.log_pos hRinf_gt)
  set ε₁ : ℝ := (C_crit / L_inf) ^ (1 / (p - 1))
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  refine ⟨C_crit, hC_crit_pos, ε₁, hε₁_pos, fun ε T hε hε_le hT_gt ⟨u, hu⟩ ↦ ?_⟩
  have hL_le : L_inf ≤ C_crit * ε ^ (-(p - 1)) :=
    rpow_threshold_le_of_le_eps1 hC_crit_pos hL_inf_pos hp1_pos hε hε_le
  have hR_crit_lt_T : R_crit < T := by
    calc R_crit < R_crit * slicingLimitConst :=
          lt_mul_of_one_lt_right (zero_lt_one.trans hR_crit_gt) one_lt_slicingLimitConst
      _ = Real.exp (Real.log (R_crit * slicingLimitConst)) :=
          (Real.exp_log (zero_lt_one.trans hRinf_gt)).symm
      _ ≤ Real.exp L_inf := Real.exp_le_exp.mpr (by dsimp [L_inf]; linarith [Real.log_pos hRinf_gt])
      _ ≤ Real.exp (C_crit * ε ^ (-(p - 1))) := Real.exp_le_exp.mpr hL_le
      _ < T := hT_gt
  let w : ℝ → ℝ := fun x ↦ (max 1 x)⁻¹
  have hw_cont : Continuous w :=
    (continuous_const.max continuous_id).inv₀ fun x ↦ by have := le_max_left (1 : ℝ) x; positivity
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ inv_nonneg.mpr (by have := le_max_left (1 : ℝ) x; positivity)
  have hσ_cont : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Ici E₀) :=
    continuousOn_id.inv₀ fun s hs ↦ (hE₀_pos.trans_le hs).ne'
  have hw_bounds : ∀ s ≥ E₀, ∀ x ∈ Icc (s + r₁) (s + r₂),
      (1 / 2) * s⁻¹ ≤ w x ∧ w x ≤ 2 * s⁻¹ := by
    intro s hs x hx; obtain ⟨hx_lo, hx_hi⟩ := strip_coord_bounds hR1 hr₁_lo (le_refl r₂) hs hx
    have hs_pos : 0 < s := hE₀_pos.trans_le hs; have hx_pos : 0 < x := by linarith
    rw [(show w x = x⁻¹ by dsimp [w]; rw [max_eq_right (by linarith : 1 ≤ x)])]
    exact ⟨(by field_simp [hs_pos.ne'] : (1 / 2) * s⁻¹ = (2 * s)⁻¹) ▸ inv_anti₀ hx_pos hx_hi,
      (inv_anti₀ (by linarith) hx_lo).trans_eq (by field_simp [hs_pos.ne'])⟩
  obtain ⟨hh_cont, hH_cont, hh_nn, hH_nn, hH_dbl, hh_lin, hH_ibp, hh_duh⟩ :=
    stripFunctional_setup_and_ibp hp hdata hu hε.le hf_nn hg_nn hr₁_lo hr₁_hi hfw_strip
      hw_cont hw_nn hσ_cont (fun s hs ↦ inv_nonneg.mpr (hE₀_pos.trans_le hs).le)
      (by positivity) two_pos hw_bounds
  let h : ℝ → ℝ := fun r ↦ ∫ x in (r + r₁)..(r + r₂), w x * u x r
  let H : ℝ → ℝ := stripFunctional w u E₀ r₁ r₂
  have hH1 : ∀ t ∈ Ico R_crit T,
      ((C₀ / 4) * ε) * t ^ (1 : ℝ) * (Real.log t) ^ (-(0 : ℝ)) *
        (Real.log (t / R_crit)) ^ (1 : ℝ) ≤ H t := by
    intro t ht
    have ht_E₀ : E₀ ≤ t := by dsimp [R_crit] at ht; linarith [ht.1]
    have hhalf_ge : E₀ ≤ t / 2 := by dsimp [R_crit] at ht; linarith [ht.1]
    have hinv_cont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc E₀ t) := hσ_cont.mono fun _ hr ↦ hr.1
    have h1 := double_integral_mono_lower le_rfl ht_E₀
      (hh_cont.mono (Icc_subset_Ico_right ht.2)) (continuousOn_const.mul hinv_cont)
      (fun r hr ↦ hh_nn r ⟨hr.1, hr.2.trans_lt ht.2⟩)
      (fun r hr ↦ hh_lin r ⟨hr.1, hr.2.trans_lt ht.2⟩)
    rw [← hH_dbl t ⟨ht_E₀, ht.2⟩] at h1
    have hG_cont := continuousOn_prefix_integral hinv_cont
    have hsum : (t / 2) * Real.log (t / R_crit) ≤ ∫ s in E₀..t, ∫ r in E₀..s, r⁻¹ := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : t / 2 ≤ t)
        (continuous_const.intervalIntegrable _ _)
        ((hG_cont.mono (Icc_subset_Icc_left hhalf_ge)).intervalIntegrable_of_Icc
          (by linarith : t / 2 ≤ t)) fun s hs ↦
          show Real.log (t / R_crit) ≤ ∫ r in E₀..s, r⁻¹ by
            rw [integral_inv_eq_log_div hE₀_pos (hhalf_ge.trans hs.1)]
            refine Real.log_le_log (div_pos (by linarith [ht.1]) (by dsimp [R_crit]; linarith)) ?_
            dsimp [R_crit]; rw [div_le_div_iff₀ (by linarith) hE₀_pos]; nlinarith [hs.1, hE₀_pos]
      rw [show (∫ _ in (t / 2)..t, Real.log (t / R_crit)) = (t / 2) * Real.log (t / R_crit) by
        simp only [intervalIntegral.integral_const, smul_eq_mul]; ring] at hmono
      exact hmono.trans (integral_sub_right_le hhalf_ge (by linarith) hG_cont fun _ hs ↦
        intervalIntegral.integral_nonneg hs.1 fun r hr ↦ inv_nonneg.mpr (hE₀_pos.trans_le hr.1).le)
    have hmul_const : ((1 / 2) * C₀ * ε) * ((t / 2) * Real.log (t / R_crit)) ≤
        ∫ s in E₀..t, ∫ r in E₀..s, ((1 / 2) * C₀ * ε) * r⁻¹ := by
      rw [double_integral_const_mul]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    have hid : ((C₀ / 4) * ε) * t ^ (1 : ℝ) * (Real.log t) ^ (-(0 : ℝ)) *
        (Real.log (t / R_crit)) ^ (1 : ℝ) =
        ((1 / 2) * C₀ * ε) * ((t / 2) * Real.log (t / R_crit)) := by
      simp only [neg_zero, Real.rpow_zero, Real.rpow_one, mul_one]; ring
    dsimp only [Pi.mul_apply, H, E₀, r₂] at h1 hmul_const ⊢
    exact hid.le.trans (hmul_const.trans h1)
  have hH2 : ∀ t ∈ Ico R_crit T,
      D₁₁ * (Real.log t) ^ (-(p - 1)) *
        ∫ s in R_crit..t, ∫ r in R_crit..s, r ^ (-(p + 1)) * (Real.log (r / R_crit)) ^ (0 : ℝ) *
          |H r| ^ p ≤ H t := by
    intro t ht; have ht_E₀ : E₀ ≤ t := by dsimp [R_crit] at ht; linarith [ht.1]
    have hh_nl : ∀ r ∈ Ico R_crit T,
        D₁₁ * (r ^ (-(p + 1)) * (Real.log r) ^ (-(p - 1)) * |H r| ^ p) ≤ h r := by
      intro r hr
      have hr_E₀ : r ∈ Ico E₀ T := ⟨by dsimp [R_crit] at hr; linarith [hr.1], hr.2⟩
      have hr_pos : 0 < r := hE₀_pos.trans_le hr_E₀.1
      have hlog_r_pos : 0 < Real.log r := Real.log_pos (hR_crit_gt.trans_le hr.1)
      rw [abs_of_nonneg (hH_nn r hr_E₀)]
      set Kp : ℝ := ∫ s in E₀..r, (r - s) * s ^ (-(1 : ℝ)) *
        ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y| ^ p
      have hM_le : (∫ s in E₀..r, ((r - s) * s⁻¹) *
          ∫ y in (s + r₁)..(s + r₂), (y - s - r₁)) ≤ 2 * R₁ ^ 2 * r * Real.log r := by
        have heq1 : (∫ s in E₀..r, ((r - s) * s⁻¹) *
            ∫ y in (s + r₁)..(s + r₂), (y - s - r₁)) =
            (2 * R₁ ^ 2) * ∫ s in E₀..r, (r - s) * s⁻¹ := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by
            rw [integral_linear_strip, show (r₂ - r₁) ^ 2 / 2 = 2 * R₁ ^ 2 by
              rw [show R₁ = (r₂ - r₁) / 2 from rfl]; ring]; ring
        have hinv_cont : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Icc E₀ r) := hσ_cont.mono fun _ hs ↦ hs.1
        have hmono_m : (∫ s in E₀..r, (r - s) * s⁻¹) ≤ r * Real.log (r / E₀) := by
          rw [← integral_inv_eq_log_div hE₀_pos hr_E₀.1, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hr_E₀.1
            (((continuousOn_const.sub continuousOn_id).mul hinv_cont).intervalIntegrable_of_Icc
              hr_E₀.1)
            ((continuousOn_const.mul hinv_cont).intervalIntegrable_of_Icc hr_E₀.1) fun _ hs ↦
            mul_le_mul_of_nonneg_right (by linarith [hs.1])
              (inv_nonneg.mpr (hE₀_pos.trans_le hs.1).le)
        have hlog_le : Real.log (r / E₀) ≤ Real.log r :=
          Real.log_le_log (div_pos hr_pos hE₀_pos) (div_le_self hr_pos.le (by linarith))
        rw [heq1]; nlinarith [mul_le_mul_of_nonneg_left hlog_le hr_pos.le, sq_nonneg R₁]
      have hHp0 := stripFunctional_holder_rpow (E₀ := E₀) (r := r) (r₁ := r₁) (r₂ := r₂)
        (ω := fun s ↦ (r - s) * s⁻¹) (α := fun _ ↦ (1 : ℝ)) (u := u)
        hp hr_E₀.1 (by dsimp [r₂]; linarith) zero_le_two (hH_nn r hr_E₀)
        ((continuousOn_const.sub continuousOn_id).mul (hσ_cont.mono fun _ hs ↦ hs.1))
        (fun _ hs ↦ mul_nonneg (by linarith [hs.2]) (inv_nonneg.mpr (hE₀_pos.trans_le hs.1).le))
        continuousOn_const (fun _ _ ↦ zero_le_one)
        ((classicalSolution_ux_reg hu).1.mono
          (prod_mono Subset.rfl (Icc_subset_Ico hE₀_pos.le hr.2)))
        (by simpa only [mul_one] using hH_ibp r hr_E₀) hM_le
      rw [(show (∫ s in E₀..r, (r - s) * s⁻¹ * (1 : ℝ) ^ p *
          ∫ y in (s + r₁)..(s + r₂), (y - s - r₁) * |deriv (fun z ↦ u z s) y| ^ p) = Kp from
        intervalIntegral.integral_congr fun _ _ ↦ by
          simp only [Real.one_rpow, mul_one, Real.rpow_neg_one])] at hHp0
      have hHp_le : H r ^ p ≤
          2 ^ (2 * p - 1) * R₁ ^ (2 * (p - 1)) * r ^ (p - 1) * (Real.log r) ^ (p - 1) * Kp := by
        have hM_rpow : (2 * R₁ ^ 2 * r * Real.log r) ^ (p - 1) =
            2 ^ (p - 1) * R₁ ^ (2 * (p - 1)) * r ^ (p - 1) * (Real.log r) ^ (p - 1) := by
          rw [Real.mul_rpow (by positivity) hlog_r_pos.le,
            Real.mul_rpow (by positivity) hr_pos.le, Real.mul_rpow zero_le_two (sq_nonneg R₁),
            ← Real.rpow_natCast, ← Real.rpow_mul hR₁_pos.le,
            show ((2 : ℕ) : ℝ) = 2 by norm_num]
        have h2_pow : (2 : ℝ) ^ p * 2 ^ (p - 1) = 2 ^ (2 * p - 1) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        exact hHp0.trans_eq (by
          rw [hM_rpow, show (2 : ℝ) ^ p * (Kp * (2 ^ (p - 1) * R₁ ^ (2 * (p - 1)) *
            r ^ (p - 1) * (Real.log r) ^ (p - 1))) =
            ((2 : ℝ) ^ p * 2 ^ (p - 1)) * R₁ ^ (2 * (p - 1)) *
              r ^ (p - 1) * (Real.log r) ^ (p - 1) * Kp by ring, h2_pow])
      have hduh_crit : (1 / (8 * r ^ 2)) * Kp ≤ h r := by
        have hd := hh_duh r hr_E₀; rw [show -|(1 : ℝ)| = -1 by simp] at hd
        have hcoef : (1 / 2) * r⁻¹ * (2 ^ (-1 : ℝ) / (2 * r)) = 1 / (8 * r ^ 2) := by
          rw [Real.rpow_neg_one]; field_simp [hr_pos.ne']; norm_num
        linarith [(show (1 / 2) * r⁻¹ * (2 ^ (-1 : ℝ) / (2 * r) * Kp) = (1 / (8 * r ^ 2)) * Kp by
          rw [← mul_assoc, hcoef])]
      have hpow_alg : D₁₁ * (r ^ (-(p + 1)) * (Real.log r) ^ (-(p - 1)) *
          (2 ^ (2 * p - 1) * R₁ ^ (2 * (p - 1)) * r ^ (p - 1) * (Real.log r) ^ (p - 1) * Kp)) =
          (1 / (8 * r ^ 2)) * Kp := by
        have h2c : (2 : ℝ) ^ (-(2 * p + 2)) * 2 ^ (2 * p - 1) = 1 / 8 := by
          rw [← Real.rpow_add two_pos,
            show -(2 * p + 2) + (2 * p - 1) = -((3 : ℕ) : ℝ) by norm_num; ring,
            Real.rpow_neg zero_le_two, Real.rpow_natCast]; norm_num
        have hR1c : R₁ ^ (-2 * (p - 1)) * R₁ ^ (2 * (p - 1)) = 1 := by
          rw [← Real.rpow_add hR₁_pos, show -2 * (p - 1) + 2 * (p - 1) = 0 by ring, Real.rpow_zero]
        have hrc : r ^ (-(p + 1)) * r ^ (p - 1) = (r ^ 2)⁻¹ := by
          rw [← Real.rpow_add hr_pos, show -(p + 1) + (p - 1) = -((2 : ℕ) : ℝ) by norm_num; ring,
            Real.rpow_neg hr_pos.le, Real.rpow_natCast]
        have hlc : (Real.log r) ^ (-(p - 1)) * (Real.log r) ^ (p - 1) = 1 := by
          rw [← Real.rpow_add hlog_r_pos, neg_add_cancel, Real.rpow_zero]
        dsimp [D₁₁]
        rw [show 2 ^ (-(2 * p + 2)) * R₁ ^ (-2 * (p - 1)) *
            (r ^ (-(p + 1)) * (Real.log r) ^ (-(p - 1)) *
              (2 ^ (2 * p - 1) * R₁ ^ (2 * (p - 1)) * r ^ (p - 1) * (Real.log r) ^ (p - 1) * Kp)) =
            (2 ^ (-(2 * p + 2)) * 2 ^ (2 * p - 1)) * (R₁ ^ (-2 * (p - 1)) * R₁ ^ (2 * (p - 1))) *
              (r ^ (-(p + 1)) * r ^ (p - 1)) *
              ((Real.log r) ^ (-(p - 1)) * (Real.log r) ^ (p - 1)) * Kp by ring,
          h2c, hR1c, hrc, hlc]; field_simp [hr_pos.ne']
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHp_le
        (mul_nonneg (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg hlog_r_pos.le _)))
        hD₁₁_pos.le).trans ((le_of_eq hpow_alg).trans hduh_crit)
    have hbase_cont : ContinuousOn (fun r : ℝ ↦
        r ^ (-(p + 1)) * (Real.log (r / R_crit)) ^ (0 : ℝ) * |H r| ^ p) (Icc R_crit t) :=
      (((continuousOn_id (s := Icc R_crit t)).rpow_const (p := -(p + 1)) fun r hr ↦
        Or.inl (by linarith [hr.1] : 0 < r).ne').mul
        (((hH_cont.mono (Icc_subset_Ico (by dsimp [R_crit]; linarith) ht.2)).abs).rpow_const
          fun _ _ ↦ Or.inr hp_pos.le)).congr fun _ _ ↦ by
        dsimp only [H, E₀, r₂]; simp only [Pi.mul_apply, id_eq, Real.rpow_zero, mul_one]
    have hrpow_cont : ContinuousOn
        (fun r : ℝ ↦ r ^ (-(p + 1)) * (Real.log r) ^ (-(p - 1)) * |H r| ^ p) (Icc R_crit t) :=
      (((continuousOn_id (s := Icc R_crit t)).rpow_const fun r hr ↦
        Or.inl (by linarith [hr.1] : 0 < r).ne').mul
        (((continuousOn_id (s := Icc R_crit t)).log fun r hr ↦
          (by linarith [hr.1] : 0 < r).ne').rpow_const fun r hr ↦
          Or.inl (Real.log_pos (hR_crit_gt.trans_le hr.1)).ne')).mul
        (((hH_cont.mono (Icc_subset_Ico (by dsimp [R_crit]; linarith) ht.2)).abs).rpow_const
          fun _ _ ↦ Or.inr hp_pos.le)
    have h2 := double_integral_mono_lower (by dsimp [R_crit]; linarith) ht.1
      (hh_cont.mono (Icc_subset_Ico_right ht.2)) (continuousOn_const.mul hrpow_cont)
      (fun r hr ↦ hh_nn r ⟨hr.1, hr.2.trans_lt ht.2⟩)
      (fun r hr ↦ hh_nl r ⟨hr.1, hr.2.trans_lt ht.2⟩)
    rw [← hH_dbl t ⟨ht_E₀, ht.2⟩] at h2
    have houter := intervalIntegral.integral_mono_on ht.1
      (((continuousOn_const (c := (Real.log t) ^ (-(p - 1)))).mul
        (continuousOn_prefix_integral hbase_cont)).intervalIntegrable_of_Icc (μ := volume) ht.1)
      ((continuousOn_prefix_integral hrpow_cont).intervalIntegrable_of_Icc ht.1) fun s hs ↦ by
        dsimp only [Pi.mul_apply]; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hs.1
          ((continuousOn_const.mul
            (hbase_cont.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1)
          ((hrpow_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
          fun r hr ↦ ?_
        have hr_pos : 0 < r := by linarith [hr.1]
        have hlog_le : (Real.log t) ^ (-(p - 1)) ≤ (Real.log r) ^ (-(p - 1)) :=
          Real.rpow_le_rpow_of_nonpos (Real.log_pos (hR_crit_gt.trans_le hr.1))
            (Real.log_le_log hr_pos (hr.2.trans hs.2)) (by linarith)
        simp only [Real.rpow_zero, mul_one]
        exact (mul_le_mul_of_nonneg_right hlog_le
          (mul_nonneg (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _))).trans_eq
          (by ring)
    dsimp only [Pi.mul_apply] at h2 houter
    rw [intervalIntegral.integral_const_mul] at houter
    rw [double_integral_const_mul] at h2
    exact ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left houter hD₁₁_pos.le)).trans h2
  have hT_le := lem3_critical_blowup (a := 1) (b := 0) (c := 1) (x := -(p - 1))
    (y := -(p + 1)) (z := 0) hp le_rfl
    (by rw [(show -(p - 1) / (p - 1) = -1 by field_simp [hp1_pos.ne'])]; norm_num)
    (by ring) le_rfl (by linarith) (by linarith) (by linarith)
    (by positivity : 0 < (C₀ / 4) * ε) hD₁₁_pos hR_crit_gt
    (hH_cont.mono (Ico_subset_Ico_left (by dsimp [R_crit]; linarith))) hH1 hH2
  rw [show -(p - 1) + 0 + 1 + (1 - 0) * (p - 1) = (1 : ℝ) by ring, div_one] at hT_le
  have hC_eq : (((C₀ / 4) * ε)⁻¹ * lem3Const D₁₁ p 1 0) ^ (p - 1) =
      C_crit * ε ^ (-(p - 1)) := by
    have hnn : 0 ≤ (C₀ / 4)⁻¹ * lem3Const D₁₁ p 1 0 :=
      mul_nonneg (by positivity) (lem3Const_pos hp hD₁₁_pos (by linarith)).le
    rw [mul_inv, mul_right_comm, rpow_mul_inv_eq hnn hε]
  rw [hC_eq, max_eq_right hL_le] at hT_le; linarith

/-- Unified blow-up theorem (`\label{thm1}`, `\eqref{T1}`): for $p > 1$, $a \le 1$, and compactly
supported nonnegative nontrivial initial data $(f, g)$ satisfying either `\eqref{fg1}` or
`\eqref{fg2}`, there exist $C > 0$ and $\varepsilon_1 > 0$ independent of $\varepsilon$ such that
no classical $C^2$ solution exists on $\mathbb{R} \times [0, T)$ when
$0 < \varepsilon \le \varepsilon_1$ and $T > C \varepsilon^{-(p-1)/(1-a)}$ ($a < 1$) or
$T > \exp(C \varepsilon^{-(p-1)})$ ($a = 1$). -/
theorem thm1_blowup {p a R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (ha : a ≤ 1) (hdata : HasCompactInitialData f g R)
    (hfg : ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, f x₀ ≠ 0)) ∨
      ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, g x₀ ≠ 0))) :
    ∃ C > 0, ∃ ε₁ > 0, ∀ ε T : ℝ, 0 < ε → ε ≤ ε₁ →
      (if a < 1 then C * ε ^ (-(p - 1) / (1 - a)) else Real.exp (C * ε ^ (-(p - 1)))) < T →
      ¬ ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p a ε T f g u := by
  rcases lt_or_eq_of_le ha with ha_lt | rfl
  · obtain ⟨C, hC, ε₁, hε₁, h⟩ := thm1_blowup_subcritical hp ha_lt hdata hfg
    exact ⟨C, hC, ε₁, hε₁, fun ε T hε hε_le hT ↦ by
      simp only [ha_lt, ↓reduceIte] at hT; exact h ε T hε hε_le hT⟩
  · obtain ⟨C, hC, ε₁, hε₁, h⟩ := thm1_blowup_critical hp hdata hfg
    exact ⟨C, hC, ε₁, hε₁, fun ε T hε hε_le hT ↦ by
      simp only [lt_self_iff_false, ↓reduceIte] at hT; exact h ε T hε hε_le hT⟩

/-- Subcritical lifespan upper bound (`\eqref{T1}_1`): for $p > 1$, $a < 1$, and compactly
supported nonnegative nontrivial initial data $(f, g)$, there exist $C > 0$ and $\varepsilon_1 > 0$
such that $T(\varepsilon) \le C \varepsilon^{-(p-1)/(1-a)}$ for all
$0 < \varepsilon \le \varepsilon_1$. -/
theorem thm1_lifespan_subcritical {p a R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (ha : a < 1) (hdata : HasCompactInitialData f g R)
    (hfg : ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, f x₀ ≠ 0)) ∨
      ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, g x₀ ≠ 0))) :
    ∃ C > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      lifespan p a ε f g ≤ ENNReal.ofReal (C * ε ^ (-(p - 1) / (1 - a))) := by
  obtain ⟨C, hC, ε₁, hε₁, h⟩ := thm1_blowup_subcritical hp ha hdata hfg
  exact ⟨C, hC, ε₁, hε₁, fun ε hε hε_le ↦ lifespan_le_of_not_exists (h ε · hε hε_le)⟩

/-- Critical lifespan upper bound (`\eqref{T1}_2`): for $p > 1$, $a = 1$, and compactly supported
nonnegative nontrivial initial data $(f, g)$, there exist $C > 0$ and $\varepsilon_1 > 0$ such that
$T(\varepsilon) \le \exp(C \varepsilon^{-(p-1)})$ for all $0 < \varepsilon \le \varepsilon_1$. -/
theorem thm1_lifespan_critical {p R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hdata : HasCompactInitialData f g R)
    (hfg : ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, f x₀ ≠ 0)) ∨
      ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, g x₀ ≠ 0))) :
    ∃ C > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      lifespan p 1 ε f g ≤ ENNReal.ofReal (Real.exp (C * ε ^ (-(p - 1)))) := by
  obtain ⟨C, hC, ε₁, hε₁, h⟩ := thm1_blowup_critical hp hdata hfg
  exact ⟨C, hC, ε₁, hε₁, fun ε hε hε_le ↦ lifespan_le_of_not_exists (h ε · hε hε_le)⟩

/-- Unified lifespan upper bound (`\eqref{T1}`): for $p > 1$, $a \le 1$, and compactly supported
nonnegative nontrivial initial data $(f, g)$, there exist $C > 0$ and $\varepsilon_1 > 0$ such that
$T(\varepsilon) \le C \varepsilon^{-(p-1)/(1-a)}$ ($a < 1$) or
$T(\varepsilon) \le \exp(C \varepsilon^{-(p-1)})$ ($a = 1$) for all
$0 < \varepsilon \le \varepsilon_1$. -/
theorem thm1_lifespan {p a R : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (ha : a ≤ 1) (hdata : HasCompactInitialData f g R)
    (hfg : ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, f x₀ ≠ 0)) ∨
      ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∃ x₀, g x₀ ≠ 0))) :
    ∃ C > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      lifespan p a ε f g ≤ ENNReal.ofReal
        (if a < 1 then C * ε ^ (-(p - 1) / (1 - a)) else Real.exp (C * ε ^ (-(p - 1)))) := by
  obtain ⟨C, hC, ε₁, hε₁, h⟩ := thm1_blowup hp ha hdata hfg
  exact ⟨C, hC, ε₁, hε₁, fun ε hε hε_le ↦ lifespan_le_of_not_exists (h ε · hε hε_le)⟩

end Papers.arxiv_2605_07310
