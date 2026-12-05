module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qianqian Li, Qiao Xin, Huicheng Yin, "Global small data radial symmetric solutions of 3D semilinear
Euler-Poisson-Darboux equations", arXiv:2608.29258, https://arxiv.org/abs/2608.29258v1. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_29258.Defs
public import Papers.arxiv_2608_29258.NonlinearKernel
public import Papers.arxiv_2608_29258.WeightedSpace

import PaperLib.Analysis.Calculus.PlanarPartial
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2608_29258.KernelEstimates
import Papers.arxiv_2608_29258.LiouvilleKernel
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Nonlinear Inhomogeneous PDE Verification (`arXiv:2608.29258`, §§4–5)

Proves `C¹`-in-`ρ` regularity of the nonlinear forcing `G_w(s, ρ) = ρ s^(-β) |w(s, |ρ|)|^p` for
`w ∈ X_κ` and `p > 1`, global `C²([1, ∞) × ℝ)` regularity of the Duhamel integral `psiNonlin`,
vanishing initial data and origin time derivative at `t = 1`, and the inhomogeneous 1D wave PDE
`∂_t^2 ψ_nonlin - ∂_r^2 ψ_nonlin - λ(λ+1)/t² ψ_nonlin = G_w`.

## Main declarations

* `nonlinearSourceDerivR`, `nonlinearSourceDerivR_continuousOn`, `hasDerivAt_nonlinearSource`:
  continuous spatial derivative of `nonlinearSource μ p w` across `ρ = 0`.
* `psiNonlin_contDiffOn_two`, `psiNonlin_ic0`, `psiNonlin_ic1`, `psiNonlin_pde`:
  global `C²` regularity, vanishing initial data, and inhomogeneous 1D wave PDE for `psiNonlin`.
* `nonlinOp_zero_hasDerivWithinAt_one`, `nonlinOp_zero_derivWithin_one`:
  vanishing right time derivative of `(T w)(s, 0)` at `s = 1`.

## Source correspondence

* `Li-XinQ-Yin_F2_.tex`:
  - Section 5: `C²` regularity and PDE verification for `\Phi w = w_lin + T w`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2608_29258

/-! ### 1. Spatial `C¹` Regularity of the Nonlinear Source `G_w` -/

section NonlinearSourceDeriv

/-- Continuous spatial derivative `∂_ρ G_w(s, ρ)` on `[1, ∞) × ℝ` for `w ∈ X_κ` and `p > 1`. -/
def nonlinearSourceDerivR (μ p : ℝ) (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 ^ (-nonlinearBeta μ p) *
    (|w (q.1, q.2)| ^ p +
      deriv (fun x : ℝ ↦ |x| ^ p) (w (q.1, q.2)) *
        (deriv (fun y ↦ y * w (q.1, y)) q.2 - w (q.1, q.2)))

private lemma hasDerivAt_abs_rpow_real {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z| ^ p) (deriv (fun z : ℝ ↦ |z| ^ p) x) x := by
  have hfun : (fun z : ℝ ↦ |z| ^ p) = fun z : ℝ ↦ ‖z‖ ^ p :=
    funext fun z ↦ by rw [Real.norm_eq_abs]
  have hd : DifferentiableAt ℝ (fun z : ℝ ↦ ‖z‖ ^ p) x :=
    (contDiff_norm_rpow (E := ℝ) hp).differentiable (by simp) x
  rw [← hfun] at hd
  exact hd.hasDerivAt

private lemma continuous_deriv_abs_rpow {p : ℝ} (hp : 1 < p) :
    Continuous (fun x : ℝ ↦ deriv (fun z : ℝ ↦ |z| ^ p) x) := by
  have hfun : (fun z : ℝ ↦ |z| ^ p) = fun z : ℝ ↦ ‖z‖ ^ p :=
    funext fun z ↦ by rw [Real.norm_eq_abs]
  have hc := (contDiff_norm_rpow (E := ℝ) hp).continuous_deriv le_rfl
  rwa [← hfun] at hc

/-- Joint continuity of `∂_ρ G_w(s, ρ)` on `[1, ∞) × ℝ` for `w ∈ X_κ` and `p > 1`. -/
theorem nonlinearSourceDerivR_continuousOn {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 1 < p)
    (w : WeightedRadialSpace κ) :
    ContinuousOn (nonlinearSourceDerivR μ p w) (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  let Ω : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
  have hp0 : 0 ≤ p := by linarith
  have hpow_s : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ (-nonlinearBeta μ p)) Ω :=
    continuousOn_fst.rpow_const fun q hq ↦ Or.inl (by linarith [Set.mem_Ici.mp hq.1])
  have hw_c : ContinuousOn (fun q : ℝ × ℝ ↦ w q) Ω := w.continuousOn
  have hpow_w : ContinuousOn (fun q : ℝ × ℝ ↦ |w q| ^ p) Ω :=
    (continuous_abs.comp_continuousOn hw_c).rpow_const fun _ _ ↦ Or.inr hp0
  have hgd : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun x : ℝ ↦ |x| ^ p) (w q)) Ω :=
    (continuous_deriv_abs_rpow hp).comp_continuousOn hw_c
  have hder : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ y * w (q.1, y)) q.2) Ω :=
    w.continuousOn_deriv_mul_snd
  exact (hpow_s.mul (hpow_w.add (hgd.mul (hder.sub hw_c)))).congr fun q _ ↦ rfl

/-- Everywhere differentiability of `ρ ↦ G_w(s, ρ)` on `ℝ` (including `ρ = 0`) for `s ≥ 1`,
`w ∈ X_κ`, and `p > 1`. -/
theorem hasDerivAt_nonlinearSource {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 1 < p)
    (w : WeightedRadialSpace κ) {s : ℝ} (hs : 1 ≤ s) (ρ : ℝ) :
    HasDerivAt (fun y ↦ nonlinearSource μ p w s y) (nonlinearSourceDerivR μ p w (s, ρ)) ρ := by
  have heq : (fun y ↦ nonlinearSource μ p w s y) =
      fun y ↦ s ^ (-nonlinearBeta μ p) * (y * |w (s, y)| ^ p) :=
    funext fun y ↦ by
      rw [nonlinearSource_def]
      have hw_ev : w (s, |y|) = w (s, y) := by
        rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg hy]
        · rw [abs_of_neg hy, w.even_snd hs y]
      rw [hw_ev]; ring
  rw [heq, nonlinearSourceDerivR]
  refine HasDerivAt.const_mul (s ^ (-nonlinearBeta μ p)) ?_
  by_cases hρ : ρ = 0
  · subst hρ
    rw [w.deriv_mul_zero hs, sub_self, mul_zero, add_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hw_cont : Continuous (fun y ↦ |w (s, y)| ^ p) := by
      have hw_sl : Continuous (fun y ↦ w (s, y)) := continuousOn_univ.mp <|
        w.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ _ ↦ ⟨hs, trivial⟩
      exact (continuous_abs.comp hw_sl).rpow_const fun _ ↦ Or.inr (by linarith)
    refine (hw_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    simp [slope_def_field, hy]
  · let P : ℝ → ℝ := fun y ↦ y * w (s, y)
    have hdP : HasDerivAt P (deriv P ρ) ρ := (w.differentiable_mul_snd hs ρ).hasDerivAt
    have hdw_raw := hdP.div (hasDerivAt_id' ρ) hρ
    have hev_w : (fun y ↦ w (s, y)) =ᶠ[𝓝 ρ] fun y ↦ P y / id y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hρ] with y (hy : y ≠ 0)
      dsimp only [P, id_eq]; field_simp [hy]
    have hdw_eq : (deriv P ρ * ρ - P ρ * 1) / ρ ^ 2 = (deriv P ρ - w (s, ρ)) / ρ := by
      dsimp only [P]; field_simp [hρ]
    have hdw : HasDerivAt (fun y ↦ w (s, y)) ((deriv P ρ - w (s, ρ)) / ρ) ρ := by
      rw [← hdw_eq]
      exact hdw_raw.congr_of_eventuallyEq hev_w
    have hpow_comp := (hasDerivAt_abs_rpow_real hp (w (s, ρ))).comp ρ hdw
    have hpow : HasDerivAt (fun y ↦ |w (s, y)| ^ p)
        (deriv (fun x : ℝ ↦ |x| ^ p) (w (s, ρ)) * ((deriv P ρ - w (s, ρ)) / ρ)) ρ := by
      simpa [Function.comp_def] using hpow_comp
    refine ((hasDerivAt_id' ρ).fun_mul hpow).congr_deriv ?_
    dsimp only [P]; field_simp [hρ]

private lemma nonlinearSourceDerivR_even {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 1 < p)
    (w : WeightedRadialSpace κ) {s : ℝ} (hs : 1 ≤ s) (ρ : ℝ) :
    nonlinearSourceDerivR μ p w (s, -ρ) = nonlinearSourceDerivR μ p w (s, ρ) := by
  have hd1 := (hasDerivAt_nonlinearSource μ hp w hs (-ρ)).comp ρ (hasDerivAt_neg ρ)
  have hd2 := (hasDerivAt_nonlinearSource μ hp w hs ρ).neg
  have heq : (fun y ↦ nonlinearSource μ p w s (-y)) = fun y ↦ -nonlinearSource μ p w s y :=
    funext fun y ↦ nonlinearSource_neg μ p w s y
  rw [Function.comp_def, heq] at hd1
  have hu := hd1.unique hd2
  linarith

end NonlinearSourceDeriv

/-! ### 2. Planar `C¹`/`C²` Promotion on `[1, ∞) × ℝ` -/

section PlanarPromotion

private lemma hasFDerivWithinAt_of_partials_Ici {F Ft Fr : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hFt_c : ContinuousOn Ft (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hFr_c : ContinuousOn Fr (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hFt : ∀ t r : ℝ, 1 ≤ t → HasDerivWithinAt (fun τ ↦ F (τ, r)) (Ft (t, r)) (Set.Ici 1) t)
    (hFr : ∀ t r : ℝ, 1 ≤ t → HasDerivAt (fun y ↦ F (t, y)) (Fr (t, r)) r) :
    let Ω : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
    ContDiffOn ℝ 1 F Ω ∧
      ∀ p ∈ Ω, HasFDerivWithinAt F
        (Ft p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fr p • ContinuousLinearMap.snd ℝ ℝ ℝ) Ω p := by
  intro Ω
  have hΩ_ud : UniqueDiffOn ℝ Ω := (uniqueDiffOn_Ici 1).prod uniqueDiffOn_univ
  let L : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    Ft p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fr p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_cont : ContinuousOn L Ω :=
    (hFt_c.smul continuousOn_const).add (hFr_c.smul continuousOn_const)
  have hfd : ∀ p ∈ Ω, HasFDerivWithinAt F (L p) Ω p := fun ⟨s₀, r₀⟩ ⟨hs₀, _⟩ ↦ by
    have hvert_o := hasDerivAt_iff_isLittleO.mp (hFr s₀ r₀ hs₀)
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp hvert_o) (half_pos hc))
    have hFt_cwa : ContinuousWithinAt Ft Ω (s₀, r₀) := hFt_c (s₀, r₀) ⟨hs₀, trivial⟩
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousWithinAt_iff.mp hFt_cwa (c / 2) (half_pos hc)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (s₀, r₀) (lt_min hδ₁ hδ₂)),
      self_mem_nhdsWithin] with ⟨s, r⟩ hdist hmem
    have hs : 1 ≤ s := hmem.1
    have hnorm_lt : ‖(s, r) - (s₀, r₀)‖ < min δ₁ δ₂ := by
      rw [← dist_eq_norm]; exact Metric.mem_ball.mp hdist
    have hr_lt₁ : |r - r₀| < δ₁ := by
      have h1 : |r - r₀| ≤ ‖(s, r) - (s₀, r₀)‖ := by simp
      exact h1.trans_lt (hnorm_lt.trans_le (min_le_left _ _))
    have hterm2 : |F (s₀, r) - F (s₀, r₀) - Fr (s₀, r₀) * (r - r₀)| ≤ c / 2 * |r - r₀| := by
      have hb := hball₁ (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using hr_lt₁))
      simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using hb
    have hterm1 : |F (s, r) - F (s₀, r) - Ft (s₀, r₀) * (s - s₀)| ≤ c / 2 * |s - s₀| := by
      by_cases hss₀ : s = s₀
      · subst hss₀; simp
      · let a := min s₀ s; let b := max s₀ s
        have ha1 : 1 ≤ a := le_min hs₀ hs
        have hab : a < b := lt_of_le_of_ne min_le_max fun h ↦
          hss₀ (by linarith [min_le_left s₀ s, min_le_right s₀ s,
            le_max_left s₀ s, le_max_right s₀ s])
        have hcont_s : ContinuousOn (fun τ ↦ F (τ, r)) (Set.Icc a b) :=
          hF.comp (continuous_id.prodMk continuous_const).continuousOn
            fun τ hτ ↦ ⟨ha1.trans hτ.1, trivial⟩
        have hder_s : ∀ τ ∈ Set.Ioo a b, HasDerivAt (fun x ↦ F (x, r)) (Ft (τ, r)) τ :=
          fun τ hτ ↦ (hFt τ r (ha1.trans hτ.1.le)).hasDerivAt
            (Ici_mem_nhds (lt_of_le_of_lt ha1 hτ.1))
        obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ F (x, r))
          (fun x ↦ Ft (x, r)) hab hcont_s hder_s
        have hτ_dist : dist (τ, r) (s₀, r₀) < δ₂ := by
          have hτ_abs : |τ - s₀| < |s - s₀| := by
            rcases le_total s₀ s with hle | hle
            · have ha' : a = s₀ := min_eq_left hle
              have hb' : b = s := max_eq_right hle
              rw [ha', hb'] at hτ
              rw [abs_of_pos (sub_pos.mpr hτ.1), abs_of_pos (sub_pos.mpr (hτ.1.trans hτ.2))]
              linarith [hτ.2]
            · have ha' : a = s := min_eq_right hle
              have hb' : b = s₀ := max_eq_left hle
              rw [ha', hb'] at hτ
              rw [abs_of_neg (sub_neg.mpr hτ.2), abs_of_neg (sub_neg.mpr (hτ.1.trans hτ.2))]
              linarith [hτ.1]
          have h1 : |τ - s₀| < δ₂ := hτ_abs.trans
            ((by simp : |s - s₀| ≤ ‖(s, r) - (s₀, r₀)‖).trans_lt
              (hnorm_lt.trans_le (min_le_right _ _)))
          have h2 : |r - r₀| < δ₂ := (by simp : |r - r₀| ≤ ‖(s, r) - (s₀, r₀)‖).trans_lt
            (hnorm_lt.trans_le (min_le_right _ _))
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt h1 h2
        have hFt_le : |Ft (τ, r) - Ft (s₀, r₀)| ≤ c / 2 := by
          have hb := hball₂ ⟨ha1.trans hτ.1.le, trivial⟩ hτ_dist
          rw [Real.dist_eq] at hb
          exact hb.le
        have hdiff_eq : F (s, r) - F (s₀, r) = Ft (τ, r) * (s - s₀) := by
          have hba : F (b, r) - F (a, r) = Ft (τ, r) * (b - a) := by
            rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
          rcases le_total s₀ s with hle | hle
          · simpa [a, b, min_eq_left hle, max_eq_right hle] using hba
          · rw [← neg_sub (F (s₀, r)), ← neg_sub s₀ s, mul_neg]
            exact congr_arg Neg.neg (by simpa [a, b, min_eq_right hle, max_eq_left hle] using hba)
        rw [hdiff_eq, ← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right hFt_le (abs_nonneg _)
    have hL_apply : L (s₀, r₀) ((s, r) - (s₀, r₀)) =
        Ft (s₀, r₀) * (s - s₀) + Fr (s₀, r₀) * (r - r₀) := by
      simp [L, smul_eq_mul]
    have hs_le : |s - s₀| ≤ ‖(s, r) - (s₀, r₀)‖ := by simp
    have hr_le : |r - r₀| ≤ ‖(s, r) - (s₀, r₀)‖ := by simp
    rw [Real.norm_eq_abs, hL_apply]
    calc |F (s, r) - F (s₀, r₀) - (Ft (s₀, r₀) * (s - s₀) + Fr (s₀, r₀) * (r - r₀))|
        = |(F (s, r) - F (s₀, r) - Ft (s₀, r₀) * (s - s₀)) +
            (F (s₀, r) - F (s₀, r₀) - Fr (s₀, r₀) * (r - r₀))| := by ring_nf
      _ ≤ |F (s, r) - F (s₀, r) - Ft (s₀, r₀) * (s - s₀)| +
            |F (s₀, r) - F (s₀, r₀) - Fr (s₀, r₀) * (r - r₀)| := abs_add_le _ _
      _ ≤ c / 2 * |s - s₀| + c / 2 * |r - r₀| := add_le_add hterm1 hterm2
      _ ≤ c / 2 * ‖(s, r) - (s₀, r₀)‖ + c / 2 * ‖(s, r) - (s₀, r₀)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hs_le (by positivity))
            (mul_le_mul_of_nonneg_left hr_le (by positivity))
      _ = c * ‖(s, r) - (s₀, r₀)‖ := by ring
  refine ⟨?_, hfd⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hΩ_ud]
  exact ⟨fun h ↦ by simp at h, L, contDiffOn_zero.mpr hL_cont, hfd⟩

private lemma contDiffOn_two_of_partials_Ici {F Ft Fr Ftt Ftr Frr : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hFt_c : ContinuousOn Ft (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hFr_c : ContinuousOn Fr (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hFtt_c : ContinuousOn Ftt (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hFtr_c : ContinuousOn Ftr (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hFrr_c : ContinuousOn Frr (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hFt : ∀ t r : ℝ, 1 ≤ t → HasDerivWithinAt (fun τ ↦ F (τ, r)) (Ft (t, r)) (Set.Ici 1) t)
    (hFr : ∀ t r : ℝ, 1 ≤ t → HasDerivAt (fun y ↦ F (t, y)) (Fr (t, r)) r)
    (hFtt : ∀ t r : ℝ, 1 ≤ t → HasDerivWithinAt (fun τ ↦ Ft (τ, r)) (Ftt (t, r)) (Set.Ici 1) t)
    (hFt_r : ∀ t r : ℝ, 1 ≤ t → HasDerivAt (fun y ↦ Ft (t, y)) (Ftr (t, r)) r)
    (hFr_t : ∀ t r : ℝ, 1 ≤ t → HasDerivWithinAt (fun τ ↦ Fr (τ, r)) (Ftr (t, r)) (Set.Ici 1) t)
    (hFrr : ∀ t r : ℝ, 1 ≤ t → HasDerivAt (fun y ↦ Fr (t, y)) (Frr (t, r)) r) :
    ContDiffOn ℝ 2 F (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  let Ω : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
  have hΩ_ud : UniqueDiffOn ℝ Ω := (uniqueDiffOn_Ici 1).prod uniqueDiffOn_univ
  have hfd_F := (hasFDerivWithinAt_of_partials_Ici hF hFt_c hFr_c hFt hFr).2
  have hFt_cd1 := (hasFDerivWithinAt_of_partials_Ici hFt_c hFtt_c hFtr_c hFtt hFt_r).1
  have hFr_cd1 := (hasFDerivWithinAt_of_partials_Ici hFr_c hFtr_c hFrr_c hFr_t hFrr).1
  let L : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    Ft p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fr p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_cd1 : ContDiffOn ℝ 1 L Ω :=
    (hFt_cd1.smul contDiffOn_const).add (hFr_cd1.smul contDiffOn_const)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hΩ_ud]
  exact ⟨by simp, L, hL_cd1, hfd_F⟩

end PlanarPromotion

/-! ### 3. Continuity and Differentiation of Duhamel Integrals (`psiNonlin`) -/

section NonlinearIntegrals

private lemma ii_of_contOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) : IntervalIntegrable f volume a b :=
  (hf.mono (Set.uIcc_of_le hab).subset).intervalIntegrable

private lemma continuousOn_unitIntegral_of_isClosed {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] {S : Set X} (hS : IsClosed S) {H : X × ℝ → ℝ}
    (hH : ContinuousOn H (S ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦ ∫ θ in (0 : ℝ)..1, H (x, θ)) S := by
  intro x₀ hx₀
  let K : Set X := Metric.closedBall x₀ 1 ∩ S
  have hHK : ContinuousOn H (K ×ˢ Set.Icc (0 : ℝ) 1) :=
    hH.mono (Set.prod_mono inter_subset_right Subset.rfl)
  have hunif := Metric.uniformContinuousOn_iff.mp
    ((((isCompact_closedBall x₀ 1).inter_right hS).prod
      isCompact_Icc).uniformContinuousOn_of_continuous hHK)
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨min 1 δ, lt_min one_pos hδ_pos, fun x hx hdist ↦ ?_⟩
  have hxK : x ∈ K := ⟨mem_closedBall.mpr (lt_of_lt_of_le hdist (min_le_left _ _)).le, hx⟩
  have hx₀K : x₀ ∈ K := ⟨mem_closedBall_self zero_le_one, hx₀⟩
  have hint : ∀ z ∈ K, IntervalIntegrable (fun θ ↦ H (z, θ)) volume 0 1 := fun z hz ↦
    ii_of_contOn_Icc zero_le_one <| hHK.comp
      ((continuous_const (y := z)).prodMk continuous_id).continuousOn fun _ hθ ↦ ⟨hz, hθ⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint x hxK) (hint x₀ hx₀K)]
  have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) 1, ‖H (x, θ) - H (x₀, θ)‖ ≤ ε / 2 := fun θ hθ ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hθ; rw [Real.norm_eq_abs, ← Real.dist_eq]
    refine (hδ (x, θ) ⟨hxK, hθ.1.le, hθ.2⟩ (x₀, θ) ⟨hx₀K, hθ.1.le, hθ.2⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg (x := x) (y := x₀))]
    exact lt_of_lt_of_le hdist (min_le_right _ _)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hle; linarith [show |1 - (0 : ℝ)| = 1 by norm_num]

private def convSigma (K₂ : ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ) (t s r : ℝ) : ℝ :=
  ∫ σ in (-(t - s))..(t - s), K₂ t s σ * H s (r - σ)

private def doubleConv (K₂ : ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..t, convSigma K₂ H t s r

private lemma convSigma_eq_rho (K₂ : ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ) (t s r : ℝ) :
    (∫ ρ in (r - (t - s))..(r + (t - s)), K₂ t s (r - ρ) * H s ρ) = convSigma K₂ H t s r := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun σ ↦ K₂ t s σ * H s (r - σ)) r (a := r - (t - s)) (b := r + (t - s))
  simp only [sub_sub_cancel] at hsub
  rw [hsub, convSigma, show r - (r + (t - s)) = -(t - s) by ring]

private lemma doubleConv_psiNonlin (μ p : ℝ) (w : ℝ × ℝ → ℝ) (t r : ℝ) :
    psiNonlin μ p w t r =
      epdConst (liouvilleLambda μ) *
        doubleConv (epdKernel (liouvilleLambda μ)) (nonlinearSource μ p w) t r := by
  rw [psiNonlin_def, doubleConv]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ convSigma_eq_rho _ _ _ _ _

private lemma convSigma_continuousOn {K₂ : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ K₂ q.1 q.2.1 q.2.2)
      { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 })
    (hH : ContinuousOn (Function.uncurry H) (Set.Ici (1 : ℝ) ×ˢ Set.univ)) :
    let S₃ : Set (ℝ × (ℝ × ℝ)) := { q | 1 ≤ q.1 ∧ 1 ≤ q.2.1 }
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ convSigma K₂ H q.1 q.2.1 q.2.2) S₃ := by
  intro S₃
  have hS₃ : IsClosed S₃ := (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const (continuous_fst.comp continuous_snd))
  let F : (ℝ × (ℝ × ℝ)) × ℝ → ℝ := fun p ↦
    K₂ p.1.1 p.1.2.1 ((p.1.1 - p.1.2.1) * (2 * p.2 - 1)) *
      H p.1.2.1 (p.1.2.2 - (p.1.1 - p.1.2.1) * (2 * p.2 - 1))
  have hm : MapsTo (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      (p.1.1, (p.1.2.1, (p.1.1 - p.1.2.1) * (2 * p.2 - 1)))) (S₃ ×ˢ Set.Icc (0 : ℝ) 1)
      { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } := by
    rintro ⟨⟨t, s, _⟩, θ⟩ ⟨⟨ht, hs⟩, hθ0, hθ1⟩
    have hsq : ((t - s) * (2 * θ - 1)) ^ 2 ≤ (t - s) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (t - s), show (2 * θ - 1) ^ 2 ≤ 1 by nlinarith]
    exact ⟨by linarith, by linarith, by
      change ((t - s) * (2 * θ - 1)) ^ 2 < t ^ 2 + s ^ 2; nlinarith⟩
  let g₁ : (ℝ × (ℝ × ℝ)) × ℝ → ℝ × (ℝ × ℝ) := fun p ↦
    (p.1.1, (p.1.2.1, (p.1.1 - p.1.2.1) * (2 * p.2 - 1)))
  let g₂ : (ℝ × (ℝ × ℝ)) × ℝ → ℝ × ℝ := fun p ↦
    (p.1.2.1, p.1.2.2 - (p.1.1 - p.1.2.1) * (2 * p.2 - 1))
  have hg₁ : Continuous g₁ := by dsimp [g₁]; fun_prop
  have hg₂ : Continuous g₂ := by dsimp [g₂]; fun_prop
  have hF : ContinuousOn F (S₃ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hK.comp hg₁.continuousOn hm).mul
      (hH.comp hg₂.continuousOn fun _ hp ↦ ⟨hp.1.2, trivial⟩)
  have hc0 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ 2 * (q.1 - q.2.1)) S₃ := by fun_prop
  refine (hc0.mul (continuousOn_unitIntegral_of_isClosed hS₃ hF)).congr fun ⟨t, s, r⟩ _ ↦ ?_
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (f := fun σ ↦ K₂ t s σ * H s (r - σ)) (a := (0 : ℝ)) (b := 1) (2 * (t - s)) (-(t - s))
  rw [smul_eq_mul, mul_zero, zero_add,
    show 2 * (t - s) * 1 + -(t - s) = t - s by ring] at hsub
  dsimp only [Pi.mul_apply, convSigma]
  rw [← hsub]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only [F]; rw [show 2 * (t - s) * θ + -(t - s) = (t - s) * (2 * θ - 1) by ring]

private lemma doubleConv_continuousOn {K₂ : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ K₂ q.1 q.2.1 q.2.2)
      { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 })
    (hH : ContinuousOn (Function.uncurry H) (Set.Ici (1 : ℝ) ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ doubleConv K₂ H q.1 q.2) (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  let Ω : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
  have hΩ : IsClosed Ω := isClosed_Ici.prod isClosed_univ
  have hcS := convSigma_continuousOn hK hH
  let g : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) := fun p ↦ (p.1.1, ((p.1.1 - 1) * p.2 + 1, p.1.2))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hF : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ convSigma K₂ H p.1.1 ((p.1.1 - 1) * p.2 + 1) p.1.2)
      (Ω ×ˢ Set.Icc (0 : ℝ) 1) :=
    hcS.comp hg.continuousOn (by
      rintro ⟨⟨t, _⟩, θ⟩ ⟨ht, hθ⟩
      have ht1 : 1 ≤ t := ht.1
      have hθ0 : 0 ≤ θ := hθ.1
      exact ⟨ht1, by change 1 ≤ (t - 1) * θ + 1; nlinarith⟩)
  have hpre : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 - 1) Ω := by fun_prop
  refine (hpre.mul
    (continuousOn_unitIntegral_of_isClosed hΩ hF)).congr fun ⟨t, r⟩ _ ↦ ?_
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (f := fun s ↦ convSigma K₂ H t s r) (a := (0 : ℝ)) (b := 1) (t - 1) 1
  rw [smul_eq_mul, mul_zero, zero_add, show (t - 1) * 1 + 1 = t by ring] at hsub
  exact hsub.symm

private lemma boundaryChar_continuousOn {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Set.Ici (1 : ℝ) ×ˢ Set.univ)) (sgn : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ s in (1 : ℝ)..q.1, H s (q.2 + sgn * (q.1 - s)))
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  let Ω : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
  have hΩ : IsClosed Ω := isClosed_Ici.prod isClosed_univ
  let g : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p ↦
    ((p.1.1 - 1) * p.2 + 1, p.1.2 + sgn * (p.1.1 - ((p.1.1 - 1) * p.2 + 1)))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hF : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ H ((p.1.1 - 1) * p.2 + 1)
      (p.1.2 + sgn * (p.1.1 - ((p.1.1 - 1) * p.2 + 1)))) (Ω ×ˢ Set.Icc (0 : ℝ) 1) :=
    hH.comp hg.continuousOn (by
      rintro ⟨⟨t, _⟩, θ⟩ ⟨ht, hθ⟩
      have ht1 : 1 ≤ t := ht.1
      have hθ0 : 0 ≤ θ := hθ.1
      exact ⟨by change 1 ≤ (t - 1) * θ + 1; nlinarith, trivial⟩)
  have hpre : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 - 1) Ω := by fun_prop
  refine (hpre.mul
    (continuousOn_unitIntegral_of_isClosed hΩ hF)).congr fun ⟨t, r⟩ _ ↦ ?_
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (f := fun s ↦ H s (r + sgn * (t - s))) (a := (0 : ℝ)) (b := 1) (t - 1) 1
  rw [smul_eq_mul, mul_zero, zero_add, show (t - 1) * 1 + 1 = t by ring] at hsub
  exact hsub.symm

private lemma kernel_cone_box_valid {t₀ : ℝ} (ht₀ : 1 ≤ t₀) {s t σ : ℝ}
    (hs : 1 ≤ s) (ht : t ∈ Set.Icc (t₀ - 1 / 4) (t₀ + 1 / 4))
    (hσ : |σ| ≤ |t₀ - s| + 1 / 4) :
    0 < t ∧ 0 < s ∧ σ ^ 2 < t ^ 2 + s ^ 2 := by
  have ht_pos : 0 < t := by linarith [ht.1]
  have hs_pos : 0 < s := by linarith
  have hσ_sq : σ ^ 2 ≤ (|t₀ - s| + 1 / 4) ^ 2 := by rw [← sq_abs σ]; gcongr
  have ht_lo : t₀ - 1 / 4 ≤ t := ht.1
  have hlt : (|t₀ - s| + 1 / 4) ^ 2 < (t₀ - 1 / 4) ^ 2 + s ^ 2 := by
    rcases le_or_gt s t₀ with hst | hst
    · rw [abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_neg (by linarith)]; nlinarith
  have ht_sq : (t₀ - 1 / 4) ^ 2 ≤ t ^ 2 := by nlinarith
  exact ⟨ht_pos, hs_pos, by nlinarith⟩

private lemma doubleConv_hasDerivWithinAt_t {K₂ K₂t : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hK_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ K₂ q.1 q.2.1 q.2.2)
      { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 })
    (hKt_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ K₂t q.1 q.2.1 q.2.2)
      { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 })
    (hK_der : ∀ t s σ : ℝ, 0 < t → 0 < s → σ ^ 2 < t ^ 2 + s ^ 2 →
      HasDerivAt (fun τ ↦ K₂ τ s σ) (K₂t t s σ) t)
    (hK_even : ∀ t s σ : ℝ, K₂ t s (-σ) = K₂ t s σ)
    (hH : ContinuousOn (Function.uncurry H) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    HasDerivWithinAt (fun τ ↦ doubleConv K₂ H τ r)
      (∫ s in (1 : ℝ)..t,
        (K₂ t s (t - s) * (H s (r - t + s) + H s (r + t - s)) +
          (∫ σ in (-(t - s))..(t - s), K₂t t s σ * H s (r - σ))))
      (Set.Ici 1) t := by
  let Ω₃ : Set (ℝ × (ℝ × ℝ)) := { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 }
  let t₂ : ℝ := t + 1 / 4
  let F : ℝ → ℝ → ℝ := fun s τ ↦ convSigma K₂ H τ s r
  let Ft : ℝ → ℝ → ℝ := fun s τ ↦
    K₂ τ s (τ - s) * (H s (r - τ + s) + H s (r + τ - s)) +
      (∫ σ in (-(τ - s))..(τ - s), K₂t τ s σ * H s (r - σ))
  have hF_c : ContinuousOn (Function.uncurry F) (Set.Icc (1 : ℝ) t₂ ×ˢ Set.Icc (1 : ℝ) t₂) :=
    (convSigma_continuousOn hK_c hH).comp
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2, (p.1, r))).continuousOn
      fun p hp ↦ ⟨hp.2.1, hp.1.1⟩
  have hFt_c : ContinuousOn (Function.uncurry Ft) (Set.Icc (1 : ℝ) t₂ ×ˢ Set.Icc (1 : ℝ) t₂) := by
    have hm1 : MapsTo (fun p : ℝ × ℝ ↦ (p.2, (p.1, p.2 - p.1)))
        (Set.Icc (1 : ℝ) t₂ ×ˢ Set.Icc (1 : ℝ) t₂) Ω₃ := fun p hp ↦ by
      have hsq : (p.2 - p.1) ^ 2 < p.2 ^ 2 + p.1 ^ 2 := by nlinarith [hp.1.1, hp.2.1]
      exact ⟨by linarith [hp.2.1], by linarith [hp.1.1], hsq⟩
    have hKb : ContinuousOn (fun p : ℝ × ℝ ↦ K₂ p.2 p.1 (p.2 - p.1))
        (Set.Icc (1 : ℝ) t₂ ×ˢ Set.Icc (1 : ℝ) t₂) :=
      hK_c.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2, (p.1, p.2 - p.1))).continuousOn hm1
    have hHp : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 (r - p.2 + p.1))
        (Set.Icc (1 : ℝ) t₂ ×ˢ Set.Icc (1 : ℝ) t₂) :=
      hH.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1, r - p.2 + p.1)).continuousOn
        fun p hp ↦ ⟨hp.1.1, trivial⟩
    have hHm : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 (r + p.2 - p.1))
        (Set.Icc (1 : ℝ) t₂ ×ˢ Set.Icc (1 : ℝ) t₂) :=
      hH.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1, r + p.2 - p.1)).continuousOn
        fun p hp ↦ ⟨hp.1.1, trivial⟩
    have hconv : ContinuousOn (fun p : ℝ × ℝ ↦
        ∫ σ in (-(p.2 - p.1))..(p.2 - p.1), K₂t p.2 p.1 σ * H p.1 (r - σ))
        (Set.Icc (1 : ℝ) t₂ ×ˢ Set.Icc (1 : ℝ) t₂) :=
      (convSigma_continuousOn hKt_c hH).comp
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2, (p.1, r))).continuousOn
        fun p hp ↦ ⟨hp.2.1, hp.1.1⟩
    exact ((hKb.mul (hHp.add hHm)).add hconv).congr fun _ _ ↦ rfl
  have hder_s : ∀ s ∈ Set.Icc (1 : ℝ) t₂, ∀ τ ∈ Set.Icc (1 : ℝ) t₂,
      HasDerivWithinAt (fun x ↦ F s x) (Ft s τ) (Set.Icc (1 : ℝ) t₂) τ := by
    intro s hs τ hτ
    let B₀ : ℝ := |τ - s| + 1 / 4
    let rect : Set (ℝ × ℝ) := Set.Icc (-B₀) B₀ ×ˢ Set.Icc (τ - 1 / 4) (τ + 1 / 4)
    have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.2, (s, q.1))) := by fun_prop
    have hm_rect : MapsTo (fun q : ℝ × ℝ ↦ (q.2, (s, q.1))) rect Ω₃ := fun q hq ↦
      kernel_cone_box_valid hτ.1 hs.1 hq.2 (abs_le.mpr hq.1)
    have hH_s : Continuous (fun σ ↦ H s (r - σ)) :=
      (continuousOn_univ.mp <| hH.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨hs.1, trivial⟩).comp (continuous_const.sub continuous_id)
    have hFi : ContinuousOn (Function.uncurry fun σ x ↦ K₂ x s σ * H s (r - σ)) rect :=
      (hK_c.comp hmap.continuousOn hm_rect).mul (hH_s.comp continuous_fst).continuousOn
    have hFti : ContinuousOn (Function.uncurry fun σ x ↦ K₂t x s σ * H s (r - σ)) rect :=
      (hKt_c.comp hmap.continuousOn hm_rect).mul (hH_s.comp continuous_fst).continuousOn
    have hder_i : ∀ σ ∈ Set.Icc (-B₀) B₀, ∀ x ∈ Set.Icc (τ - 1 / 4) (τ + 1 / 4),
        HasDerivAt (fun y ↦ K₂ y s σ * H s (r - σ)) (K₂t x s σ * H s (r - σ)) x :=
      fun σ hσ x hx ↦ by
        obtain ⟨hx0, hs0, hsq⟩ := kernel_cone_box_valid hτ.1 hs.1 hx (abs_le.mpr hσ)
        exact (hK_der x s σ hx0 hs0 hsq).mul_const (H s (r - σ))
    have hnhds : ∀ᶠ x in 𝓝 τ, x ∈ Set.Icc (τ - 1 / 4) (τ + 1 / 4) :=
      Icc_mem_nhds (by linarith) (by linarith)
    have hlim_abs : ∀ᶠ x in 𝓝 τ,
        -(x - s) ∈ Set.Icc (-B₀) B₀ ∧ (x - s) ∈ Set.Icc (-B₀) B₀ := by
      filter_upwards [hnhds] with x hx
      have hx1 : τ - 1 / 4 ≤ x := hx.1
      have hx2 : x ≤ τ + 1 / 4 := hx.2
      have hxt : |x - τ| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      have habs : |x - s| ≤ B₀ := calc
        |x - s| = |(τ - s) + (x - τ)| := by ring_nf
        _ ≤ |τ - s| + |x - τ| := abs_add_le _ _
        _ ≤ |τ - s| + 1 / 4 := by linarith
      have h1 := abs_le.mp habs
      exact ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, h1⟩
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (r := fun x ↦ -(x - s)) (s := fun x ↦ x - s) (A := -B₀) (B := B₀) (δ := 1 / 4) (t₀ := τ)
      (r' := -1) (s' := 1) (by norm_num) hFi hFti hder_i
      (by filter_upwards [hlim_abs] with x hx; exact hx.1)
      (by filter_upwards [hlim_abs] with x hx; exact hx.2)
      (((hasDerivAt_id τ).sub_const s).neg.congr_deriv (by ring))
      (((hasDerivAt_id τ).sub_const s).congr_deriv (by ring))
    refine (hleib.congr_deriv ?_).hasDerivWithinAt
    dsimp only [Ft]
    rw [hK_even τ s (τ - s), show r - (τ - s) = r - τ + s by ring,
      show r - -(τ - s) = r + τ - s by ring]
    ring
  have ht2 : 1 ≤ t₂ := by dsimp [t₂]; linarith
  have htt2 : t ≤ t₂ := by dsimp [t₂]; linarith
  have hleib_out := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (F := F) (Ft := Ft) (s := id) (A := 1) (B := t₂) (t₁ := 1) (t₂ := t₂) (a := 1) (t₀ := t)
    (s' := 1) hF_c hFt_c hder_s ⟨le_rfl, ht2⟩ ⟨ht, htt2⟩ self_mem_nhdsWithin
    (hasDerivWithinAt_id t (Set.Icc 1 t₂))
  have hF_self : F t t = 0 := by dsimp [F, convSigma]; simp
  simp only [id_eq, hF_self, zero_add, mul_one] at hleib_out
  have heq_nhds : Set.Icc (1 : ℝ) t₂ ∈ 𝓝[Set.Ici (1 : ℝ)] t := by
    rw [show Set.Icc (1 : ℝ) t₂ = Set.Ici (1 : ℝ) ∩ Set.Iic t₂ from rfl]
    exact inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iic_mem_nhds (by dsimp [t₂]; linarith)))
  exact hleib_out.mono_of_mem_nhdsWithin heq_nhds

private lemma doubleConv_hasDerivAt_r {K₂ : ℝ → ℝ → ℝ → ℝ} {H Hr : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ K₂ q.1 q.2.1 q.2.2)
      { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 })
    (hH : ContinuousOn (Function.uncurry H) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hHr : ContinuousOn (Function.uncurry Hr) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hder : ∀ s y : ℝ, 1 ≤ s → HasDerivAt (fun z ↦ H s z) (Hr s y) y)
    {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    HasDerivAt (fun y ↦ doubleConv K₂ H t y) (doubleConv K₂ Hr t r) r := by
  let Ω₃ : Set (ℝ × (ℝ × ℝ)) := { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 }
  have hder_in : ∀ s ∈ Set.Icc (1 : ℝ) t, ∀ y ∈ Set.Icc (r - 1) (r + 1),
      HasDerivAt (fun z ↦ convSigma K₂ H t s z) (convSigma K₂ Hr t s y) y := by
    rintro s ⟨hs1, hst⟩ y _
    let rect : Set (ℝ × ℝ) := Set.Icc (-(t - s)) (t - s) ×ˢ Set.Icc (y - 1) (y + 1)
    have hm : MapsTo (fun σ : ℝ ↦ (t, (s, σ))) (Set.Icc (-(t - s)) (t - s)) Ω₃ := fun σ hσ ↦ by
      have hsq : σ ^ 2 ≤ (t - s) ^ 2 := by
        rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hσ) 2
      exact ⟨by linarith, by linarith, by change σ ^ 2 < t ^ 2 + s ^ 2; nlinarith⟩
    have hK_sl : ContinuousOn (fun σ ↦ K₂ t s σ) (Set.Icc (-(t - s)) (t - s)) :=
      hK.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn hm
    have hF_in : ContinuousOn (Function.uncurry fun σ z ↦ K₂ t s σ * H s (z - σ)) rect :=
      (hK_sl.comp (continuousOn_fst (s := rect)) (by rintro ⟨_, _⟩ hq; exact hq.1)).mul
        (hH.comp (continuous_const.prodMk (continuous_snd.sub continuous_fst)).continuousOn
          fun _ _ ↦ ⟨hs1, trivial⟩)
    have hFt_in : ContinuousOn (Function.uncurry fun σ z ↦ K₂ t s σ * Hr s (z - σ)) rect :=
      (hK_sl.comp (continuousOn_fst (s := rect)) (by rintro ⟨_, _⟩ hq; exact hq.1)).mul
        (hHr.comp (continuous_const.prodMk (continuous_snd.sub continuous_fst)).continuousOn
          fun _ _ ↦ ⟨hs1, trivial⟩)
    have hmem_l : -(t - s) ∈ Set.Icc (-(t - s)) (t - s) := ⟨le_rfl, by linarith⟩
    have hmem_r : t - s ∈ Set.Icc (-(t - s)) (t - s) := ⟨by linarith, le_rfl⟩
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (r := fun _ ↦ -(t - s)) (s := fun _ ↦ t - s) (A := -(t - s)) (B := t - s) (δ := 1)
      (t₀ := y) (r' := 0) (s' := 0) one_pos hF_in hFt_in
      (fun σ _ z _ ↦ by
        have hd := ((hder s (z - σ) hs1).comp z ((hasDerivAt_id z).sub_const σ))
        simpa [Function.comp_def, mul_neg_one] using hd.const_mul (K₂ t s σ))
      (Eventually.of_forall fun _ ↦ hmem_l) (Eventually.of_forall fun _ ↦ hmem_r)
      (hasDerivAt_const y _) (hasDerivAt_const y _)
    refine hleib.congr_deriv ?_
    simp [convSigma]
  let R : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) t ×ˢ Set.Icc (r - 1) (r + 1)
  have hF_out : ContinuousOn (Function.uncurry fun s y ↦ convSigma K₂ H t s y) R :=
    (convSigma_continuousOn hK hH).comp
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (t, p)).continuousOn
      fun p hp ↦ ⟨ht, hp.1.1⟩
  have hFt_out : ContinuousOn (Function.uncurry fun s y ↦ convSigma K₂ Hr t s y) R :=
    (convSigma_continuousOn hK hHr).comp
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (t, p)).continuousOn
      fun p hp ↦ ⟨ht, hp.1.1⟩
  have hleib_out := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (A := 1) (B := t) (δ := 1) (a := 1) (t₀ := r) (s := fun _ ↦ t) (s' := 0)
    one_pos hF_out hFt_out hder_in ⟨le_rfl, ht⟩ (Eventually.of_forall fun _ ↦ ⟨ht, le_rfl⟩)
    (hasDerivAt_const r t)
  refine hleib_out.congr_deriv ?_
  simp [doubleConv]

end NonlinearIntegrals

/-! ### 4. Global `C²` Regularity, Initial Conditions, and PDE for `psiNonlin` -/

section NonlinearPDEVerification

private lemma epdKernel_contDiffOn_triple (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ epdKernel lam q.1 q.2.1 q.2.2)
      { q : ℝ × (ℝ × ℝ) | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } :=
  (epdKernel_contDiffOn lam).comp
    (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_snd))).contDiffOn fun _ hq ↦ hq

private lemma isOpen_epdKernelDomain_triple :
    IsOpen { q : ℝ × (ℝ × ℝ) | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt ((continuous_snd.comp continuous_snd).pow 2)
        ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))))

private lemma hasDerivAt_triple_fst {G₀ : ℝ × (ℝ × ℝ) → ℝ}
    {Ω₃ : Set (ℝ × (ℝ × ℝ))} (hΩ₃ : IsOpen Ω₃) (hG₀ : ContDiffOn ℝ ∞ G₀ Ω₃)
    {t s σ : ℝ} (hq : (t, (s, σ)) ∈ Ω₃) :
    HasDerivAt (fun τ ↦ G₀ (τ, (s, σ))) (fderiv ℝ G₀ (t, (s, σ)) (1, (0, 0))) t := by
  have hfd := ((hG₀.contDiffAt (hΩ₃.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hmap : HasDerivAt (fun τ : ℝ ↦ (τ, (s, σ))) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) t :=
    (hasDerivAt_id' t).prodMk ((hasDerivAt_const t s).prodMk (hasDerivAt_const t σ))
  exact hfd.comp_hasDerivAt t hmap

private lemma hasDerivAt_triple_thd {G₀ : ℝ × (ℝ × ℝ) → ℝ}
    {Ω₃ : Set (ℝ × (ℝ × ℝ))} (hΩ₃ : IsOpen Ω₃) (hG₀ : ContDiffOn ℝ ∞ G₀ Ω₃)
    {t s σ : ℝ} (hq : (t, (s, σ)) ∈ Ω₃) :
    HasDerivAt (fun y ↦ G₀ (t, (s, y))) (fderiv ℝ G₀ (t, (s, σ)) (0, (0, 1))) σ := by
  have hfd := ((hG₀.contDiffAt (hΩ₃.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hmap : HasDerivAt (fun y : ℝ ↦ (t, (s, y))) ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) σ :=
    (hasDerivAt_const σ t).prodMk ((hasDerivAt_const σ s).prodMk (hasDerivAt_id' σ))
  exact hfd.comp_hasDerivAt σ hmap

private lemma epdKernel_derivs_triple (lam : ℝ) :
    let Ω₃ : Set (ℝ × (ℝ × ℝ)) :=
      { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 }
    let Kt : ℝ → ℝ → ℝ → ℝ := fun t s σ ↦ deriv (fun τ ↦ epdKernel lam τ s σ) t
    let Ktt : ℝ → ℝ → ℝ → ℝ := fun t s σ ↦ deriv (fun τ ↦ Kt τ s σ) t
    let Kσ : ℝ → ℝ → ℝ → ℝ := fun t s σ ↦ deriv (fun y ↦ epdKernel lam t s y) σ
    let Kσσ : ℝ → ℝ → ℝ → ℝ := fun t s σ ↦ deriv (fun y ↦ Kσ t s y) σ
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ epdKernel lam q.1 q.2.1 q.2.2) Ω₃ ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ Kt q.1 q.2.1 q.2.2) Ω₃ ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ Ktt q.1 q.2.1 q.2.2) Ω₃ ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ Kσ q.1 q.2.1 q.2.2) Ω₃ ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ Kσσ q.1 q.2.1 q.2.2) Ω₃ ∧
      (∀ t s σ : ℝ, (t, (s, σ)) ∈ Ω₃ →
        HasDerivAt (fun τ ↦ epdKernel lam τ s σ) (Kt t s σ) t ∧
        HasDerivAt (fun τ ↦ Kt τ s σ) (Ktt t s σ) t ∧
        HasDerivAt (fun y ↦ epdKernel lam t s y) (Kσ t s σ) σ ∧
        HasDerivAt (fun y ↦ Kσ t s y) (Kσσ t s σ) σ) ∧
      (∀ t s σ : ℝ, Kt t s (-σ) = Kt t s σ) ∧
      (∀ t s : ℝ, 0 < t → 0 < s → Kt t s (t - s) + Kσ t s (t - s) = 0) := by
  intro Ω₃ Kt Ktt Kσ Kσσ
  have hΩ₃ : IsOpen Ω₃ := isOpen_epdKernelDomain_triple
  let K₀ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ epdKernel lam q.1 q.2.1 q.2.2
  have hK₀ : ContDiffOn ℝ ∞ K₀ Ω₃ := epdKernel_contDiffOn_triple lam
  let Ft₀ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ K₀ q (1, (0, 0))
  let Fσ₀ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ K₀ q (0, (0, 1))
  let Ftt₀ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ Ft₀ q (1, (0, 0))
  let Fσσ₀ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ fderiv ℝ Fσ₀ q (0, (0, 1))
  have hFt₀ : ContDiffOn ℝ ∞ Ft₀ Ω₃ :=
    (hK₀.fderiv_of_isOpen hΩ₃ le_rfl).clm_apply contDiffOn_const
  have hFσ₀ : ContDiffOn ℝ ∞ Fσ₀ Ω₃ :=
    (hK₀.fderiv_of_isOpen hΩ₃ le_rfl).clm_apply contDiffOn_const
  have hFtt₀ : ContDiffOn ℝ ∞ Ftt₀ Ω₃ :=
    (hFt₀.fderiv_of_isOpen hΩ₃ le_rfl).clm_apply contDiffOn_const
  have hFσσ₀ : ContDiffOn ℝ ∞ Fσσ₀ Ω₃ :=
    (hFσ₀.fderiv_of_isOpen hΩ₃ le_rfl).clm_apply contDiffOn_const
  have hKt_eq : ∀ q ∈ Ω₃, Kt q.1 q.2.1 q.2.2 = Ft₀ q := fun ⟨t, s, σ⟩ hq ↦
    (hasDerivAt_triple_fst hΩ₃ hK₀ hq).deriv
  have hKσ_eq : ∀ q ∈ Ω₃, Kσ q.1 q.2.1 q.2.2 = Fσ₀ q := fun ⟨t, s, σ⟩ hq ↦
    (hasDerivAt_triple_thd hΩ₃ hK₀ hq).deriv
  have hKtt_eq : ∀ q ∈ Ω₃, Ktt q.1 q.2.1 q.2.2 = Ftt₀ q := fun ⟨t, s, σ⟩ hq ↦ by
    have hmem : { τ : ℝ | (τ, (s, σ)) ∈ Ω₃ } ∈ 𝓝 t :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ₃.mem_nhds hq)
    have hev : (fun τ ↦ Kt τ s σ) =ᶠ[𝓝 t] fun τ ↦ Ft₀ (τ, (s, σ)) := by
      filter_upwards [hmem] with τ hτ using hKt_eq (τ, (s, σ)) hτ
    rw [show Ktt t s σ = deriv (fun τ ↦ Kt τ s σ) t from rfl, hev.deriv_eq]
    exact (hasDerivAt_triple_fst hΩ₃ hFt₀ hq).deriv
  have hKσσ_eq : ∀ q ∈ Ω₃, Kσσ q.1 q.2.1 q.2.2 = Fσσ₀ q := fun ⟨t, s, σ⟩ hq ↦ by
    let g_σ : ℝ → ℝ × (ℝ × ℝ) := fun y ↦ (t, (s, y))
    have hmem : { y : ℝ | g_σ y ∈ Ω₃ } ∈ 𝓝 σ :=
      (by fun_prop : Continuous g_σ).continuousAt.preimage_mem_nhds (hΩ₃.mem_nhds hq)
    have hev : (fun y ↦ Kσ t s y) =ᶠ[𝓝 σ] fun y ↦ Fσ₀ (t, (s, y)) := by
      filter_upwards [hmem] with y hy using hKσ_eq (t, (s, y)) hy
    rw [show Kσσ t s σ = deriv (fun y ↦ Kσ t s y) σ from rfl, hev.deriv_eq]
    exact (hasDerivAt_triple_thd hΩ₃ hFσ₀ hq).deriv
  refine ⟨hK₀.continuousOn, hFt₀.continuousOn.congr fun q hq ↦ hKt_eq q hq,
    hFtt₀.continuousOn.congr fun q hq ↦ hKtt_eq q hq,
    hFσ₀.continuousOn.congr fun q hq ↦ hKσ_eq q hq,
    hFσσ₀.continuousOn.congr fun q hq ↦ hKσσ_eq q hq,
    fun t s σ hq ↦ ?_, fun t s σ ↦ ?_, fun t s ht hs ↦ ?_⟩
  · have h1 := (hasDerivAt_triple_fst hΩ₃ hK₀ hq).congr_deriv (hKt_eq _ hq).symm
    have h3 := (hasDerivAt_triple_thd hΩ₃ hK₀ hq).congr_deriv (hKσ_eq _ hq).symm
    have hmem_t : { τ : ℝ | (τ, (s, σ)) ∈ Ω₃ } ∈ 𝓝 t :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ₃.mem_nhds hq)
    have h2 : HasDerivAt (fun τ ↦ Kt τ s σ) (Ktt t s σ) t := by
      have hd := (hasDerivAt_triple_fst hΩ₃ hFt₀ hq).congr_deriv (hKtt_eq _ hq).symm
      exact hd.congr_of_eventuallyEq (by
        filter_upwards [hmem_t] with τ hτ using hKt_eq (τ, (s, σ)) hτ)
    let g_y : ℝ → ℝ × (ℝ × ℝ) := fun y ↦ (t, (s, y))
    have hmem_y : { y : ℝ | g_y y ∈ Ω₃ } ∈ 𝓝 σ :=
      (by fun_prop : Continuous g_y).continuousAt.preimage_mem_nhds (hΩ₃.mem_nhds hq)
    have h4 : HasDerivAt (fun y ↦ Kσ t s y) (Kσσ t s σ) σ := by
      have hd := (hasDerivAt_triple_thd hΩ₃ hFσ₀ hq).congr_deriv (hKσσ_eq _ hq).symm
      exact hd.congr_of_eventuallyEq (by
        filter_upwards [hmem_y] with y hy using hKσ_eq (t, (s, y)) hy)
    exact ⟨h1, h2, h3, h4⟩
  · dsimp only [Kt]; congr 1; ext τ; exact epdKernel_neg lam τ s σ
  · have hq : (t, (s, t - s)) ∈ Ω₃ := ⟨ht, hs, by change (t - s) ^ 2 < t ^ 2 + s ^ 2; nlinarith⟩
    have hfd := ((hK₀.contDiffAt (hΩ₃.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have hmap : HasDerivAt (fun τ : ℝ ↦ (τ, (s, τ - s))) ((1 : ℝ), ((0 : ℝ), (1 : ℝ))) t :=
      (hasDerivAt_id' t).prodMk ((hasDerivAt_const t s).prodMk ((hasDerivAt_id' t).sub_const s))
    have hcomp := hfd.comp_hasDerivAt t hmap
    have hev : (fun τ ↦ K₀ (τ, (s, τ - s))) =ᶠ[𝓝 t] fun _ ↦ (4 : ℝ) ^ lam := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
      exact epdKernel_sub_self lam hτ hs
    have h0 := (hasDerivAt_const t ((4 : ℝ) ^ lam)).congr_of_eventuallyEq hev
    have hsum : fderiv ℝ K₀ (t, (s, t - s)) (1, (0, 1)) =
        Kt t s (t - s) + Kσ t s (t - s) := by
      have hvec : ((1 : ℝ), ((0 : ℝ), (1 : ℝ))) =
          ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
        ext <;> simp
      rw [hvec, map_add, hKt_eq _ hq, hKσ_eq _ hq]
    rw [← hsum]
    exact hcomp.unique h0

private lemma integral_one_to_fst_continuousOn {H : ℝ → ℝ → ℝ → ℝ}
    (hH : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ H q.1 q.2.1 q.2.2)
      { q | 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ q.1 }) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ s in (1 : ℝ)..q.1, H q.1 s q.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  let Ω : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
  have hΩ : IsClosed Ω := isClosed_Ici.prod isClosed_univ
  let g : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) := fun p ↦ (p.1.1, ((p.1.1 - 1) * p.2 + 1, p.1.2))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hF : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ H p.1.1 ((p.1.1 - 1) * p.2 + 1) p.1.2)
      (Ω ×ˢ Set.Icc (0 : ℝ) 1) :=
    hH.comp hg.continuousOn (by
      rintro ⟨⟨t, _⟩, θ⟩ ⟨ht, hθ⟩
      have ht1 : 1 ≤ t := ht.1
      have hθ0 : 0 ≤ θ := hθ.1
      have hθ1 : θ ≤ 1 := hθ.2
      exact ⟨ht1, by change 1 ≤ (t - 1) * θ + 1; nlinarith,
        by change (t - 1) * θ + 1 ≤ t; nlinarith⟩)
  have hpre : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 - 1) Ω := by fun_prop
  refine (hpre.mul (continuousOn_unitIntegral_of_isClosed hΩ hF)).congr fun ⟨t, r⟩ _ ↦ ?_
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (f := fun s ↦ H t s r) (a := (0 : ℝ)) (b := 1) (t - 1) 1
  rw [smul_eq_mul, mul_zero, zero_add, show (t - 1) * 1 + 1 = t by ring] at hsub
  exact hsub.symm

private lemma integral_one_to_t_hasDerivAt_r {F Fy : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hFy : ContinuousOn (Function.uncurry Fy) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hder : ∀ s y : ℝ, 1 ≤ s → HasDerivAt (fun z ↦ F s z) (Fy s y) y)
    {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    HasDerivAt (fun y ↦ ∫ s in (1 : ℝ)..t, F s y) (∫ s in (1 : ℝ)..t, Fy s r) r := by
  let R : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) t ×ˢ Set.Icc (r - 1) (r + 1)
  have hF_R : ContinuousOn (Function.uncurry F) R :=
    hF.mono fun p hp ↦ ⟨hp.1.1, trivial⟩
  have hFy_R : ContinuousOn (Function.uncurry Fy) R :=
    hFy.mono fun p hp ↦ ⟨hp.1.1, trivial⟩
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (A := 1) (B := t) (δ := 1) (a := 1) (t₀ := r) (s := fun _ ↦ t) (s' := 0)
    one_pos hF_R hFy_R (fun s hs y _ ↦ hder s y hs.1) ⟨le_rfl, ht⟩
    (Eventually.of_forall fun _ ↦ ⟨ht, le_rfl⟩) (hasDerivAt_const r t)
  exact hleib.congr_deriv (by simp)

private lemma convSigma_ibp_Gr {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 1 < p)
    (w : WeightedRadialSpace κ)
    {A Aσ : ℝ → ℝ → ℝ → ℝ}
    (hA_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ A q.1 q.2.1 q.2.2)
      { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 })
    (hAσ_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ Aσ q.1 q.2.1 q.2.2)
      { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 })
    (hder : ∀ t s σ : ℝ, 0 < t → 0 < s → σ ^ 2 < t ^ 2 + s ^ 2 →
      HasDerivAt (fun y ↦ A t s y) (Aσ t s σ) σ)
    {t s : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (y : ℝ) :
    convSigma A (fun s z ↦ nonlinearSourceDerivR μ p w (s, z)) t s y =
      A t s (-(t - s)) * nonlinearSource μ p w s (y + t - s) -
        A t s (t - s) * nonlinearSource μ p w s (y - t + s) +
        convSigma Aσ (nonlinearSource μ p w) t s y := by
  let Ω₃ : Set (ℝ × (ℝ × ℝ)) := { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 }
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hp0 : 0 ≤ p := by linarith
  let a : ℝ := -(t - s); let b : ℝ := t - s
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hIcc_eq : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hm : MapsTo (fun σ : ℝ ↦ (t, (s, σ))) (Set.Icc a b) Ω₃ := fun σ hσ ↦ by
    have hsq : σ ^ 2 ≤ (t - s) ^ 2 := by
      rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hσ) 2
    exact ⟨ht0, hs0, by change σ ^ 2 < t ^ 2 + s ^ 2; nlinarith⟩
  have hA_sl : ContinuousOn (fun σ ↦ A t s σ) (Set.uIcc a b) :=
    hIcc_eq ▸ hA_c.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn hm
  have hAσ_sl : ContinuousOn (fun σ ↦ Aσ t s σ) (Set.uIcc a b) :=
    hIcc_eq ▸ hAσ_c.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn hm
  have hG_c := nonlinearSource_continuousOn μ hp0 w
  have hGr_c := nonlinearSourceDerivR_continuousOn μ hp w
  have hv_sl : ContinuousOn (fun σ ↦ -nonlinearSource μ p w s (y - σ)) (Set.uIcc a b) :=
    (hG_c.comp (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn
      fun _ _ ↦ ⟨hs, trivial⟩).neg
  have hv'_sl : ContinuousOn (fun σ ↦ nonlinearSourceDerivR μ p w (s, y - σ)) (Set.uIcc a b) :=
    hGr_c.comp (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn
      fun _ _ ↦ ⟨hs, trivial⟩
  have hderA : ∀ σ ∈ Set.Ioo (min a b) (max a b), HasDerivAt (fun z ↦ A t s z) (Aσ t s σ) σ :=
    fun σ hσ ↦ by
      rw [min_eq_left hab, max_eq_right hab] at hσ
      have hmem := hm ⟨hσ.1.le, hσ.2.le⟩
      exact hder t s σ hmem.1 hmem.2.1 hmem.2.2
  have hderv : ∀ σ ∈ Set.Ioo (min a b) (max a b),
      HasDerivAt (fun z ↦ -nonlinearSource μ p w s (y - z))
        (nonlinearSourceDerivR μ p w (s, y - σ)) σ := fun σ _ ↦ by
    have hd := (hasDerivAt_nonlinearSource μ hp w hs (y - σ)).comp σ
      ((hasDerivAt_const σ y).sub (hasDerivAt_id' σ))
    simpa [Function.comp_def] using hd.fun_neg.congr_deriv (by ring)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) (u := A t s) (u' := Aσ t s)
    (v := fun σ ↦ -nonlinearSource μ p w s (y - σ))
    (v' := fun σ ↦ nonlinearSourceDerivR μ p w (s, y - σ))
    hA_sl hv_sl hderA hderv hAσ_sl.intervalIntegrable hv'_sl.intervalIntegrable
  dsimp only [convSigma, a, b] at hibp ⊢
  simp only [mul_neg, intervalIntegral.integral_neg] at hibp
  rw [show y - (t - s) = y - t + s by ring, show y - -(t - s) = y + t - s by ring] at hibp
  linarith

private lemma doubleConv_K_hasDerivWithinAt_t (lam : ℝ) {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    HasDerivWithinAt (fun τ ↦ doubleConv (epdKernel lam) H τ r)
      ((4 : ℝ) ^ lam * (∫ s in (1 : ℝ)..t, (H s (r - t + s) + H s (r + t - s))) +
        doubleConv (fun τ s σ ↦ deriv (fun x ↦ epdKernel lam x s σ) τ) H t r)
      (Set.Ici 1) t := by
  let Kt : ℝ → ℝ → ℝ → ℝ := fun τ s σ ↦ deriv (fun x ↦ epdKernel lam x s σ) τ
  obtain ⟨hK_c, hKt_c, _, _, _, hK_ders, _, _⟩ := epdKernel_derivs_triple lam
  have hd := doubleConv_hasDerivWithinAt_t hK_c hKt_c
    (fun τ s σ hτ hs hσ ↦ (hK_ders τ s σ ⟨hτ, hs, hσ⟩).1) (epdKernel_neg lam) hH ht r
  refine hd.congr_deriv ?_
  have hHm_sl : ContinuousOn (fun s : ℝ ↦ H s (r - t + s)) (Set.Icc 1 t) :=
    hH.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, r - t + s)).continuousOn
      (fun (s : ℝ) (hs : s ∈ Set.Icc (1 : ℝ) t) ↦ ⟨hs.1, trivial⟩)
  have hHp_sl : ContinuousOn (fun s : ℝ ↦ H s (r + t - s)) (Set.Icc 1 t) :=
    hH.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, r + t - s)).continuousOn
      (fun (s : ℝ) (hs : s ∈ Set.Icc (1 : ℝ) t) ↦ ⟨hs.1, trivial⟩)
  have hi1 : IntervalIntegrable
      (fun s ↦ (4 : ℝ) ^ lam * (H s (r - t + s) + H s (r + t - s))) volume 1 t :=
    ii_of_contOn_Icc ht <| (continuousOn_const (c := (4 : ℝ) ^ lam)).mul (hHm_sl.add hHp_sl)
  have hi2 : IntervalIntegrable (fun s ↦ convSigma Kt H t s r) volume 1 t :=
    ii_of_contOn_Icc ht <| (convSigma_continuousOn (K₂ := Kt) hKt_c hH).comp
      (by fun_prop : Continuous fun s : ℝ ↦ (t, (s, r))).continuousOn
      (fun (s : ℝ) (hs : s ∈ Set.Icc (1 : ℝ) t) ↦ ⟨ht, hs.1⟩)
  have hcongr : (∫ s in (1 : ℝ)..t,
      (epdKernel lam t s (t - s) * (H s (r - t + s) + H s (r + t - s)) +
        ∫ σ in (-(t - s))..(t - s), Kt t s σ * H s (r - σ))) =
      ∫ s in (1 : ℝ)..t,
        ((4 : ℝ) ^ lam * (H s (r - t + s) + H s (r + t - s)) + convSigma Kt H t s r) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht] at hs
      rw [epdKernel_sub_self lam (by linarith) (by linarith [hs.1]), convSigma]
  rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  rfl

private lemma doubleConv_dt_hasDerivWithinAt_t {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 1 < p)
    (w : WeightedRadialSpace κ) {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    let lam := liouvilleLambda μ
    let Kt : ℝ → ℝ → ℝ → ℝ := fun τ s σ ↦ deriv (fun x ↦ epdKernel lam x s σ) τ
    let Ktt : ℝ → ℝ → ℝ → ℝ := fun τ s σ ↦ deriv (fun x ↦ Kt x s σ) τ
    let G : ℝ → ℝ → ℝ := nonlinearSource μ p w
    let Gr : ℝ → ℝ → ℝ := fun s y ↦ nonlinearSourceDerivR μ p w (s, y)
    HasDerivWithinAt
      (fun τ ↦ (4 : ℝ) ^ lam * (∫ s in (1 : ℝ)..τ, (G s (r - τ + s) + G s (r + τ - s))) +
        doubleConv Kt G τ r)
      (2 * (4 : ℝ) ^ lam * G t r +
        (4 : ℝ) ^ lam * (∫ s in (1 : ℝ)..t, (Gr s (r + t - s) - Gr s (r - t + s))) +
        (∫ s in (1 : ℝ)..t, Kt t s (t - s) * (G s (r - t + s) + G s (r + t - s))) +
        doubleConv Ktt G t r)
      (Set.Ici 1) t := by
  intro lam Kt Ktt G Gr
  obtain ⟨_, hKt_c, hKtt_c, _, _, hK_ders, hKt_even, _⟩ := epdKernel_derivs_triple lam
  have hG_c : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    nonlinearSource_continuousOn μ (by linarith) w
  have hGr_c : ContinuousOn (Function.uncurry Gr) (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    nonlinearSourceDerivR_continuousOn μ hp w
  let t₂ : ℝ := t + 1 / 4
  have ht2 : 1 ≤ t₂ := by dsimp [t₂]; linarith
  have htt2 : t ≤ t₂ := by dsimp [t₂]; linarith
  let Rbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) t₂ ×ˢ Set.Icc (1 : ℝ) t₂
  let F : ℝ → ℝ → ℝ := fun s τ ↦ G s (r - τ + s) + G s (r + τ - s)
  let Ft : ℝ → ℝ → ℝ := fun s τ ↦ Gr s (r + τ - s) - Gr s (r - τ + s)
  have hF_R : ContinuousOn (Function.uncurry F) Rbox :=
    (hG_c.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1, r - q.2 + q.1)).continuousOn
      (fun (q : ℝ × ℝ) (hq : q ∈ Rbox) ↦ ⟨hq.1.1, trivial⟩)).add
    (hG_c.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1, r + q.2 - q.1)).continuousOn
      (fun (q : ℝ × ℝ) (hq : q ∈ Rbox) ↦ ⟨hq.1.1, trivial⟩))
  have hFt_R : ContinuousOn (Function.uncurry Ft) Rbox :=
    (hGr_c.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1, r + q.2 - q.1)).continuousOn
      (fun (q : ℝ × ℝ) (hq : q ∈ Rbox) ↦ ⟨hq.1.1, trivial⟩)).sub
    (hGr_c.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1, r - q.2 + q.1)).continuousOn
      (fun (q : ℝ × ℝ) (hq : q ∈ Rbox) ↦ ⟨hq.1.1, trivial⟩))
  have hder_s : ∀ s ∈ Set.Icc (1 : ℝ) t₂, ∀ τ ∈ Set.Icc (1 : ℝ) t₂,
      HasDerivWithinAt (fun x ↦ F s x) (Ft s τ) (Set.Icc (1 : ℝ) t₂) τ := fun s hs τ _ ↦ by
    have hd1 := (hasDerivAt_nonlinearSource μ hp w hs.1 (r - τ + s)).comp_of_eq τ
      (((hasDerivAt_const τ r).sub (hasDerivAt_id' τ)).add_const s) (by simp)
    have hd2 := (hasDerivAt_nonlinearSource μ hp w hs.1 (r + τ - s)).comp_of_eq τ
      (((hasDerivAt_const τ r).add (hasDerivAt_id' τ)).sub_const s) (by simp)
    exact ((hd1.fun_add hd2).congr_deriv (by dsimp [Ft]; ring)).hasDerivWithinAt
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (F := F) (Ft := Ft) (s := id) (A := 1) (B := t₂) (t₁ := 1) (t₂ := t₂) (a := 1) (t₀ := t)
    (s' := 1) hF_R hFt_R hder_s ⟨le_rfl, ht2⟩ ⟨ht, htt2⟩ self_mem_nhdsWithin
    (hasDerivWithinAt_id t (Set.Icc 1 t₂))
  have heq_nhds : Set.Icc (1 : ℝ) t₂ ∈ 𝓝[Set.Ici (1 : ℝ)] t := by
    rw [show Set.Icc (1 : ℝ) t₂ = Set.Ici (1 : ℝ) ∩ Set.Iic t₂ from rfl]
    exact inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iic_mem_nhds (by dsimp [t₂]; linarith)))
  have hbd_deriv : HasDerivWithinAt
      (fun τ ↦ (4 : ℝ) ^ lam * ∫ s in (1 : ℝ)..τ, (G s (r - τ + s) + G s (r + τ - s)))
      (2 * (4 : ℝ) ^ lam * G t r +
        (4 : ℝ) ^ lam * ∫ s in (1 : ℝ)..t, (Gr s (r + t - s) - Gr s (r - t + s)))
      (Set.Ici 1) t := by
    have h1 := (hleib.mono_of_mem_nhdsWithin heq_nhds).const_mul ((4 : ℝ) ^ lam)
    refine h1.congr_deriv ?_
    dsimp only [F, Ft]; simp only [id_eq, sub_add_cancel, add_sub_cancel_right, mul_one]; ring
  have hd_conv := doubleConv_hasDerivWithinAt_t hKt_c hKtt_c
    (fun τ s σ hτ hs hσ ↦ (hK_ders τ s σ ⟨hτ, hs, hσ⟩).2.1) hKt_even hG_c ht r
  have hconv_eq : (∫ s in (1 : ℝ)..t,
      (Kt t s (t - s) * (G s (r - t + s) + G s (r + t - s)) +
        ∫ σ in (-(t - s))..(t - s), Ktt t s σ * G s (r - σ))) =
      (∫ s in (1 : ℝ)..t, Kt t s (t - s) * (G s (r - t + s) + G s (r + t - s))) +
        doubleConv Ktt G t r := by
    have hi1 : IntervalIntegrable
        (fun s ↦ Kt t s (t - s) * (G s (r - t + s) + G s (r + t - s))) volume 1 t := by
      have hm1 : MapsTo (fun s : ℝ ↦ (t, (s, t - s))) (Set.Icc 1 t)
          { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } :=
        fun s hs ↦ ⟨by linarith, by linarith [hs.1], by
          change (t - s) ^ 2 < t ^ 2 + s ^ 2; nlinarith [hs.1]⟩
      have hKt_sl : ContinuousOn (fun s : ℝ ↦ Kt t s (t - s)) (Set.Icc 1 t) :=
        hKt_c.comp (by fun_prop : Continuous fun s : ℝ ↦ (t, (s, t - s))).continuousOn hm1
      have hGm_sl : ContinuousOn (fun s : ℝ ↦ G s (r - t + s)) (Set.Icc 1 t) :=
        hG_c.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, r - t + s)).continuousOn
          fun _ hs ↦ ⟨hs.1, trivial⟩
      have hGp_sl : ContinuousOn (fun s : ℝ ↦ G s (r + t - s)) (Set.Icc 1 t) :=
        hG_c.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, r + t - s)).continuousOn
          fun _ hs ↦ ⟨hs.1, trivial⟩
      exact ii_of_contOn_Icc ht (hKt_sl.mul (hGm_sl.add hGp_sl))
    have hi2 : IntervalIntegrable (fun s ↦ convSigma Ktt G t s r) volume 1 t :=
      ii_of_contOn_Icc ht <| (convSigma_continuousOn (K₂ := Ktt) hKtt_c hG_c).comp
        (by fun_prop : Continuous fun s : ℝ ↦ (t, (s, r))).continuousOn
        fun _ hs ↦ ⟨ht, hs.1⟩
    exact intervalIntegral.integral_add hi1 hi2
  refine (hbd_deriv.fun_add hd_conv).congr_deriv ?_
  rw [hconv_eq]; ring

private lemma doubleConv_K_Gr_hasDerivAt_r {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 1 < p)
    (w : WeightedRadialSpace κ) {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    let lam := liouvilleLambda μ
    let Kσ : ℝ → ℝ → ℝ → ℝ := fun τ s σ ↦ deriv (fun z ↦ epdKernel lam τ s z) σ
    let Gr : ℝ → ℝ → ℝ := fun s y ↦ nonlinearSourceDerivR μ p w (s, y)
    HasDerivAt (fun y ↦ doubleConv (epdKernel lam) Gr t y)
      ((4 : ℝ) ^ lam * (∫ s in (1 : ℝ)..t, (Gr s (r + t - s) - Gr s (r - t + s))) +
        doubleConv Kσ Gr t r) r := by
  intro lam Kσ Gr
  let G : ℝ → ℝ → ℝ := nonlinearSource μ p w
  obtain ⟨hK_c, _, _, hKσ_c, _, hK_ders, _, _⟩ := epdKernel_derivs_triple lam
  have hG_c : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    nonlinearSource_continuousOn μ (by linarith) w
  have hGr_c : ContinuousOn (Function.uncurry Gr) (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    nonlinearSourceDerivR_continuousOn μ hp w
  let Ω : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
  have hIr_eq_ibp : ∀ y : ℝ, doubleConv (epdKernel lam) Gr t y =
      (4 : ℝ) ^ lam * (∫ s in (1 : ℝ)..t, (G s (y + t - s) - G s (y - t + s))) +
        doubleConv Kσ G t y := fun y ↦ by
    dsimp only [doubleConv]
    have hGp_sl : ContinuousOn (fun s : ℝ ↦ G s (y + t - s)) (Set.Icc 1 t) :=
      hG_c.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, y + t - s)).continuousOn
        fun _ hs ↦ ⟨hs.1, trivial⟩
    have hGm_sl : ContinuousOn (fun s : ℝ ↦ G s (y - t + s)) (Set.Icc 1 t) :=
      hG_c.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, y - t + s)).continuousOn
        fun _ hs ↦ ⟨hs.1, trivial⟩
    have hi1 : IntervalIntegrable
        (fun s ↦ (4 : ℝ) ^ lam * (G s (y + t - s) - G s (y - t + s))) volume 1 t :=
      ii_of_contOn_Icc ht <| (continuousOn_const (c := (4 : ℝ) ^ lam)).mul (hGp_sl.sub hGm_sl)
    have hi2 : IntervalIntegrable (fun s ↦ convSigma Kσ G t s y) volume 1 t :=
      ii_of_contOn_Icc ht <| (convSigma_continuousOn (K₂ := Kσ) hKσ_c hG_c).comp
        (by fun_prop : Continuous fun s : ℝ ↦ (t, (s, y))).continuousOn
        fun _ hs ↦ ⟨ht, hs.1⟩
    have hcongr : (∫ s in (1 : ℝ)..t, convSigma (epdKernel lam) Gr t s y) =
        ∫ s in (1 : ℝ)..t,
          ((4 : ℝ) ^ lam * (G s (y + t - s) - G s (y - t + s)) + convSigma Kσ G t s y) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs
        have hibp := convSigma_ibp_Gr μ hp w hK_c hKσ_c
          (fun τ s' σ hτ hs' hσ ↦ (hK_ders τ s' σ ⟨hτ, hs', hσ⟩).2.2.1) hs.1 hs.2 y
        have ht0 : 0 < t := by linarith
        have hs0 : 0 < s := by linarith [hs.1]
        have hK_neg : epdKernel lam t s (-(t - s)) = (4 : ℝ) ^ lam := by
          rw [epdKernel_neg, epdKernel_sub_self lam ht0 hs0]
        have hK_pos : epdKernel lam t s (t - s) = (4 : ℝ) ^ lam :=
          epdKernel_sub_self lam ht0 hs0
        rw [hK_neg, hK_pos] at hibp
        linarith
    rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  have hF_c : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 (q.2 + t - q.1) - G q.1 (q.2 - t + q.1)) Ω :=
    (hG_c.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1, q.2 + t - q.1)).continuousOn
      (fun (q : ℝ × ℝ) (hq : q ∈ Ω) ↦ ⟨hq.1, trivial⟩)).sub
    (hG_c.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1, q.2 - t + q.1)).continuousOn
      (fun (q : ℝ × ℝ) (hq : q ∈ Ω) ↦ ⟨hq.1, trivial⟩))
  have hFy_c : ContinuousOn (fun q : ℝ × ℝ ↦ Gr q.1 (q.2 + t - q.1) - Gr q.1 (q.2 - t + q.1)) Ω :=
    (hGr_c.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1, q.2 + t - q.1)).continuousOn
      (fun (q : ℝ × ℝ) (hq : q ∈ Ω) ↦ ⟨hq.1, trivial⟩)).sub
    (hGr_c.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1, q.2 - t + q.1)).continuousOn
      (fun (q : ℝ × ℝ) (hq : q ∈ Ω) ↦ ⟨hq.1, trivial⟩))
  have hbd := integral_one_to_t_hasDerivAt_r
    (F := fun s y ↦ G s (y + t - s) - G s (y - t + s))
    (Fy := fun s y ↦ Gr s (y + t - s) - Gr s (y - t + s))
    hF_c hFy_c
    (fun s y hs ↦ by
      have hd1 := (hasDerivAt_nonlinearSource μ hp w hs (y + t - s)).comp_of_eq y
        (((hasDerivAt_id' y).add_const t).sub_const s) (by simp)
      have hd2 := (hasDerivAt_nonlinearSource μ hp w hs (y - t + s)).comp_of_eq y
        (((hasDerivAt_id' y).sub_const t).add_const s) (by simp)
      exact (hd1.fun_sub hd2).congr_deriv (by dsimp [Gr]; ring))
    ht r
  have hd2 := doubleConv_hasDerivAt_r (K₂ := Kσ) hKσ_c hG_c hGr_c
    (fun s y hs ↦ hasDerivAt_nonlinearSource μ hp w hs y) ht r
  exact ((hbd.const_mul ((4 : ℝ) ^ lam)).fun_add hd2).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ hIr_eq_ibp y)

/-- Global `C²` regularity of `ψ_nonlin(t, r)` on `[1, ∞) × ℝ` for `w ∈ X_κ` and `p > 1`. -/
theorem psiNonlin_contDiffOn_two {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 1 < p)
    (w : WeightedRadialSpace κ) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ psiNonlin μ p w q.1 q.2) (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  let lam := liouvilleLambda μ
  let Kt : ℝ → ℝ → ℝ → ℝ := fun t s σ ↦ deriv (fun τ ↦ epdKernel lam τ s σ) t
  let Ktt : ℝ → ℝ → ℝ → ℝ := fun t s σ ↦ deriv (fun τ ↦ Kt τ s σ) t
  let Kσ : ℝ → ℝ → ℝ → ℝ := fun t s σ ↦ deriv (fun y ↦ epdKernel lam t s y) σ
  obtain ⟨hK_c, hKt_c, hKtt_c, hKσ_c, _, _, _, _⟩ := epdKernel_derivs_triple lam
  have hp0 : 0 ≤ p := by linarith
  let G : ℝ → ℝ → ℝ := nonlinearSource μ p w
  let Gr : ℝ → ℝ → ℝ := fun s y ↦ nonlinearSourceDerivR μ p w (s, y)
  have hG_c : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    nonlinearSource_continuousOn μ hp0 w
  have hGr_c : ContinuousOn (Function.uncurry Gr) (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    nonlinearSourceDerivR_continuousOn μ hp w
  let Ω : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
  let I : ℝ × ℝ → ℝ := fun q ↦ doubleConv (epdKernel lam) G q.1 q.2
  let It : ℝ × ℝ → ℝ := fun q ↦
    (4 : ℝ) ^ lam * (∫ s in (1 : ℝ)..q.1, (G s (q.2 - q.1 + s) + G s (q.2 + q.1 - s))) +
      doubleConv Kt G q.1 q.2
  let Ir : ℝ × ℝ → ℝ := fun q ↦ doubleConv (epdKernel lam) Gr q.1 q.2
  let Itr : ℝ × ℝ → ℝ := fun q ↦
    (4 : ℝ) ^ lam * (∫ s in (1 : ℝ)..q.1, (Gr s (q.2 - q.1 + s) + Gr s (q.2 + q.1 - s))) +
      doubleConv Kt Gr q.1 q.2
  let Irr : ℝ × ℝ → ℝ := fun q ↦
    (4 : ℝ) ^ lam * (∫ s in (1 : ℝ)..q.1, (Gr s (q.2 + q.1 - s) - Gr s (q.2 - q.1 + s))) +
      doubleConv Kσ Gr q.1 q.2
  let Itt : ℝ × ℝ → ℝ := fun q ↦
    2 * (4 : ℝ) ^ lam * G q.1 q.2 +
      (4 : ℝ) ^ lam * (∫ s in (1 : ℝ)..q.1, (Gr s (q.2 + q.1 - s) - Gr s (q.2 - q.1 + s))) +
      (∫ s in (1 : ℝ)..q.1, Kt q.1 s (q.1 - s) * (G s (q.2 - q.1 + s) + G s (q.2 + q.1 - s))) +
      doubleConv Ktt G q.1 q.2
  have hchar_c : ∀ (H : ℝ → ℝ → ℝ), ContinuousOn (Function.uncurry H) Ω →
      ContinuousOn (fun q : ℝ × ℝ ↦ ∫ s in (1 : ℝ)..q.1, H s (q.2 - q.1 + s)) Ω ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ ∫ s in (1 : ℝ)..q.1, H s (q.2 + q.1 - s)) Ω := fun H hH ↦
    ⟨(boundaryChar_continuousOn hH (-1)).congr fun q _ ↦
        intervalIntegral.integral_congr fun s _ ↦ by ring_nf,
      (boundaryChar_continuousOn hH 1).congr fun q _ ↦
        intervalIntegral.integral_congr fun s _ ↦ by ring_nf⟩
  have hchar_split : ∀ (H : ℝ → ℝ → ℝ), ContinuousOn (Function.uncurry H) Ω →
      ∀ t r : ℝ, 1 ≤ t →
        ((∫ s in (1 : ℝ)..t, (H s (r - t + s) + H s (r + t - s))) =
          (∫ s in (1 : ℝ)..t, H s (r - t + s)) + ∫ s in (1 : ℝ)..t, H s (r + t - s)) ∧
        ((∫ s in (1 : ℝ)..t, (H s (r + t - s) - H s (r - t + s))) =
          (∫ s in (1 : ℝ)..t, H s (r + t - s)) - ∫ s in (1 : ℝ)..t, H s (r - t + s)) :=
    fun H hH t r ht ↦ by
      have hi : ∀ sgn : ℝ, IntervalIntegrable (fun s ↦ H s (r + sgn * (t - s))) volume 1 t :=
        fun sgn ↦ ii_of_contOn_Icc ht <| hH.comp
          (continuous_id.prodMk (continuous_const.add
            (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn
          fun s hs ↦ ⟨hs.1, trivial⟩
      have hi1 := hi (-1); have hi2 := hi 1
      have heq1 : (fun s ↦ H s (r - t + s)) = fun s ↦ H s (r + (-1) * (t - s)) :=
        funext fun s ↦ by ring_nf
      have heq2 : (fun s ↦ H s (r + t - s)) = fun s ↦ H s (r + 1 * (t - s)) :=
        funext fun s ↦ by ring_nf
      rw [← heq1] at hi1; rw [← heq2] at hi2
      exact ⟨intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_sub hi2 hi1⟩
  have hI_c : ContinuousOn I Ω := doubleConv_continuousOn hK_c hG_c
  have hIr_c : ContinuousOn Ir Ω := doubleConv_continuousOn hK_c hGr_c
  have hIt_c : ContinuousOn It Ω := by
    obtain ⟨hc1, hc2⟩ := hchar_c G hG_c
    refine (((continuousOn_const (c := (4 : ℝ) ^ lam)).mul (hc1.add hc2)).add
      (doubleConv_continuousOn (K₂ := Kt) hKt_c hG_c)).congr ?_
    rintro ⟨t, r⟩ hq; simp only [Pi.add_apply, Pi.mul_apply, It]
    rw [(hchar_split G hG_c t r hq.1).1]
  have hItr_c : ContinuousOn Itr Ω := by
    obtain ⟨hc1, hc2⟩ := hchar_c Gr hGr_c
    refine (((continuousOn_const (c := (4 : ℝ) ^ lam)).mul (hc1.add hc2)).add
      (doubleConv_continuousOn (K₂ := Kt) hKt_c hGr_c)).congr ?_
    rintro ⟨t, r⟩ hq; simp only [Pi.add_apply, Pi.mul_apply, Itr]
    rw [(hchar_split Gr hGr_c t r hq.1).1]
  have hIrr_c : ContinuousOn Irr Ω := by
    obtain ⟨hc1, hc2⟩ := hchar_c Gr hGr_c
    refine (((continuousOn_const (c := (4 : ℝ) ^ lam)).mul (hc2.sub hc1)).add
      (doubleConv_continuousOn (K₂ := Kσ) hKσ_c hGr_c)).congr ?_
    rintro ⟨t, r⟩ hq; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Irr]
    rw [(hchar_split Gr hGr_c t r hq.1).2]
  have hItt_c : ContinuousOn Itt Ω := by
    obtain ⟨hc1, hc2⟩ := hchar_c Gr hGr_c
    have hKb_int : ContinuousOn
        (fun q : ℝ × ℝ ↦ ∫ s in (1 : ℝ)..q.1,
          Kt q.1 s (q.1 - s) * (G s (q.2 - q.1 + s) + G s (q.2 + q.1 - s))) Ω := by
      refine integral_one_to_fst_continuousOn
        (H := fun t s r ↦ Kt t s (t - s) * (G s (r - t + s) + G s (r + t - s))) ?_
      let D₃ : Set (ℝ × (ℝ × ℝ)) := { q | 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ q.1 }
      have hm : MapsTo (fun q : ℝ × (ℝ × ℝ) ↦ (q.1, (q.2.1, q.1 - q.2.1))) D₃
          { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } :=
        fun q hq ↦ ⟨by linarith [hq.1], by linarith [hq.2.1], by
          change (q.1 - q.2.1) ^ 2 < q.1 ^ 2 + q.2.1 ^ 2; nlinarith [hq.1, hq.2.1]⟩
      have hKt_b : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ Kt q.1 q.2.1 (q.1 - q.2.1)) D₃ :=
        hKt_c.comp
          (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ (q.1, (q.2.1, q.1 - q.2.1))).continuousOn
          hm
      have hGm : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ G q.2.1 (q.2.2 - q.1 + q.2.1)) D₃ :=
        hG_c.comp
          (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ (q.2.1, q.2.2 - q.1 + q.2.1)).continuousOn
          (fun (q : ℝ × (ℝ × ℝ)) (hq : q ∈ D₃) ↦ ⟨hq.2.1, trivial⟩)
      have hGp : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ G q.2.1 (q.2.2 + q.1 - q.2.1)) D₃ :=
        hG_c.comp
          (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ (q.2.1, q.2.2 + q.1 - q.2.1)).continuousOn
          (fun (q : ℝ × (ℝ × ℝ)) (hq : q ∈ D₃) ↦ ⟨hq.2.1, trivial⟩)
      exact hKt_b.mul (hGm.add hGp)
    refine (((((continuousOn_const (c := 2 * (4 : ℝ) ^ lam)).mul hG_c).add
      ((continuousOn_const (c := (4 : ℝ) ^ lam)).mul (hc2.sub hc1))).add
      hKb_int).add (doubleConv_continuousOn (K₂ := Ktt) hKtt_c hG_c)).congr ?_
    rintro ⟨t, r⟩ hq; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.uncurry, Itt]
    rw [(hchar_split Gr hGr_c t r hq.1).2]
  have hI_t : ∀ t r : ℝ, 1 ≤ t →
      HasDerivWithinAt (fun τ ↦ I (τ, r)) (It (t, r)) (Set.Ici 1) t :=
    fun t r ht ↦ doubleConv_K_hasDerivWithinAt_t lam hG_c ht r
  have hI_r : ∀ t r : ℝ, 1 ≤ t → HasDerivAt (fun y ↦ I (t, y)) (Ir (t, r)) r := fun t r ht ↦
    doubleConv_hasDerivAt_r hK_c hG_c hGr_c
      (fun s y hs ↦ hasDerivAt_nonlinearSource μ hp w hs y) ht r
  have hIrr_d : ∀ t r : ℝ, 1 ≤ t → HasDerivAt (fun y ↦ Ir (t, y)) (Irr (t, r)) r :=
    fun t r ht ↦ doubleConv_K_Gr_hasDerivAt_r μ hp w ht r
  have hIr_t : ∀ t r : ℝ, 1 ≤ t →
      HasDerivWithinAt (fun τ ↦ Ir (τ, r)) (Itr (t, r)) (Set.Ici 1) t :=
    fun t r ht ↦ doubleConv_K_hasDerivWithinAt_t lam hGr_c ht r
  have hIt_r : ∀ t r : ℝ, 1 ≤ t →
      HasDerivAt (fun y ↦ It (t, y)) (Itr (t, r)) r := fun t r ht ↦ by
    have hF_c : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 (q.2 - t + q.1) + G q.1 (q.2 + t - q.1)) Ω :=
      (hG_c.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1, q.2 - t + q.1)).continuousOn
        (fun (q : ℝ × ℝ) (hq : q ∈ Ω) ↦ ⟨hq.1, trivial⟩)).add
      (hG_c.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1, q.2 + t - q.1)).continuousOn
        (fun (q : ℝ × ℝ) (hq : q ∈ Ω) ↦ ⟨hq.1, trivial⟩))
    have hFy_c :
        ContinuousOn (fun q : ℝ × ℝ ↦ Gr q.1 (q.2 - t + q.1) + Gr q.1 (q.2 + t - q.1)) Ω :=
      (hGr_c.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1, q.2 - t + q.1)).continuousOn
        (fun (q : ℝ × ℝ) (hq : q ∈ Ω) ↦ ⟨hq.1, trivial⟩)).add
      (hGr_c.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1, q.2 + t - q.1)).continuousOn
        (fun (q : ℝ × ℝ) (hq : q ∈ Ω) ↦ ⟨hq.1, trivial⟩))
    have hbd := integral_one_to_t_hasDerivAt_r
      (F := fun s y ↦ G s (y - t + s) + G s (y + t - s))
      (Fy := fun s y ↦ Gr s (y - t + s) + Gr s (y + t - s))
      hF_c hFy_c
      (fun s y hs ↦ by
        have hd1 := (hasDerivAt_nonlinearSource μ hp w hs (y - t + s)).comp_of_eq y
          (((hasDerivAt_id' y).sub_const t).add_const s) (by simp)
        have hd2 := (hasDerivAt_nonlinearSource μ hp w hs (y + t - s)).comp_of_eq y
          (((hasDerivAt_id' y).add_const t).sub_const s) (by simp)
        exact (hd1.fun_add hd2).congr_deriv (by dsimp [Gr]; ring))
      ht r
    have hd2 := doubleConv_hasDerivAt_r (K₂ := Kt) hKt_c hG_c hGr_c
      (fun s y hs ↦ hasDerivAt_nonlinearSource μ hp w hs y) ht r
    exact (hbd.const_mul ((4 : ℝ) ^ lam)).fun_add hd2
  have hIt_t : ∀ t r : ℝ, 1 ≤ t →
      HasDerivWithinAt (fun τ ↦ It (τ, r)) (Itt (t, r)) (Set.Ici 1) t :=
    fun t r ht ↦ doubleConv_dt_hasDerivWithinAt_t μ hp w ht r
  have hI_cd2 : ContDiffOn ℝ 2 I Ω :=
    contDiffOn_two_of_partials_Ici hI_c hIt_c hIr_c hItt_c hItr_c hIrr_c
      hI_t hI_r hIt_t hIt_r hIr_t hIrr_d
  exact (contDiffOn_const.mul hI_cd2).congr fun q _ ↦ doubleConv_psiNonlin μ p w q.1 q.2

/-- Vanishing initial position `ψ_nonlin(1, r) = 0` at `t = 1`. -/
@[simp]
theorem psiNonlin_ic0 (μ p : ℝ) (w : ℝ × ℝ → ℝ) (r : ℝ) :
    psiNonlin μ p w 1 r = 0 := by
  rw [psiNonlin_def, intervalIntegral.integral_same, mul_zero]

/-- Vanishing initial velocity `∂_t ψ_nonlin(1, r) = 0` at `t = 1` for `w ∈ X_κ` and `p > 1`. -/
theorem psiNonlin_ic1 {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 1 < p)
    (w : WeightedRadialSpace κ) (r : ℝ) :
    derivWithin (fun s ↦ psiNonlin μ p w s r) (Set.Ici 1) 1 = 0 := by
  let lam := liouvilleLambda μ
  have hd := (doubleConv_K_hasDerivWithinAt_t lam
    (nonlinearSource_continuousOn μ (by linarith) w) le_rfl r).const_mul (epdConst lam)
  simp only [doubleConv, intervalIntegral.integral_same, mul_zero, add_zero] at hd
  have hd' := hd.congr (fun s _ ↦ doubleConv_psiNonlin μ p w s r)
    (doubleConv_psiNonlin μ p w 1 r)
  exact hd'.derivWithin (uniqueDiffOn_Ici 1 1 le_rfl)

/-- Exact inhomogeneous 1D wave PDE
`∂_t^2 ψ_nonlin - ∂_r^2 ψ_nonlin - λ(λ+1)/t² ψ_nonlin = G_w` on `[1, ∞) × ℝ`. -/
theorem psiNonlin_pde {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 1 < p)
    (w : WeightedRadialSpace κ) {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    derivWithin (fun s ↦ derivWithin (fun τ ↦ psiNonlin μ p w τ r) (Set.Ici 1) s)
        (Set.Ici 1) t -
      deriv (deriv (fun y ↦ psiNonlin μ p w t y)) r -
      liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * psiNonlin μ p w t r =
      nonlinearSource μ p w t r := by
  let lam := liouvilleLambda μ
  let Kt : ℝ → ℝ → ℝ → ℝ := fun t s σ ↦ deriv (fun τ ↦ epdKernel lam τ s σ) t
  let Ktt : ℝ → ℝ → ℝ → ℝ := fun t s σ ↦ deriv (fun τ ↦ Kt τ s σ) t
  let Kσ : ℝ → ℝ → ℝ → ℝ := fun t s σ ↦ deriv (fun y ↦ epdKernel lam t s y) σ
  let Kσσ : ℝ → ℝ → ℝ → ℝ := fun t s σ ↦ deriv (fun y ↦ Kσ t s y) σ
  obtain ⟨hK_c, hKt_c, hKtt_c, hKσ_c, hKσσ_c, hK_ders, _, hK_bd_sum⟩ :=
    epdKernel_derivs_triple lam
  have hp0 : 0 ≤ p := by linarith
  let G : ℝ → ℝ → ℝ := nonlinearSource μ p w
  let Gr : ℝ → ℝ → ℝ := fun s y ↦ nonlinearSourceDerivR μ p w (s, y)
  have hG_c : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    nonlinearSource_continuousOn μ hp0 w
  have hGr_c : ContinuousOn (Function.uncurry Gr) (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    nonlinearSourceDerivR_continuousOn μ hp w
  let I : ℝ × ℝ → ℝ := fun q ↦ doubleConv (epdKernel lam) G q.1 q.2
  let It : ℝ × ℝ → ℝ := fun q ↦
    (4 : ℝ) ^ lam * (∫ s in (1 : ℝ)..q.1, (G s (q.2 - q.1 + s) + G s (q.2 + q.1 - s))) +
      doubleConv Kt G q.1 q.2
  let Irr : ℝ × ℝ → ℝ := fun q ↦
    (4 : ℝ) ^ lam * (∫ s in (1 : ℝ)..q.1, (Gr s (q.2 + q.1 - s) - Gr s (q.2 - q.1 + s))) +
      doubleConv Kσ Gr q.1 q.2
  let Itt : ℝ × ℝ → ℝ := fun q ↦
    2 * (4 : ℝ) ^ lam * G q.1 q.2 +
      (4 : ℝ) ^ lam * (∫ s in (1 : ℝ)..q.1, (Gr s (q.2 + q.1 - s) - Gr s (q.2 - q.1 + s))) +
      (∫ s in (1 : ℝ)..q.1, Kt q.1 s (q.1 - s) * (G s (q.2 - q.1 + s) + G s (q.2 + q.1 - s))) +
      doubleConv Ktt G q.1 q.2
  have hdt1_ev : derivWithin (fun τ ↦ psiNonlin μ p w τ r) (Set.Ici 1) =ᶠ[𝓝[Set.Ici 1] t]
      fun τ ↦ epdConst lam * It (τ, r) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hd := ((doubleConv_K_hasDerivWithinAt_t lam hG_c hτ r).const_mul
      (epdConst lam)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ doubleConv_psiNonlin μ p w x r)
      (doubleConv_psiNonlin μ p w τ r)
    exact hd.derivWithin (uniqueDiffOn_Ici 1 τ hτ)
  have hdt2_val : derivWithin (fun s ↦ derivWithin (fun τ ↦ psiNonlin μ p w τ r) (Set.Ici 1) s)
      (Set.Ici 1) t = epdConst lam * Itt (t, r) := by
    have h2 := ((doubleConv_dt_hasDerivWithinAt_t μ hp w ht r).const_mul
      (epdConst lam)).congr_of_eventuallyEq hdt1_ev (hdt1_ev.self_of_nhdsWithin ht)
    exact h2.derivWithin (uniqueDiffOn_Ici 1 t ht)
  have hdr1_eq : deriv (fun y ↦ psiNonlin μ p w t y) =
      fun y ↦ epdConst lam * doubleConv (epdKernel lam) Gr t y := by
    ext y
    have hd := ((doubleConv_hasDerivAt_r hK_c hG_c hGr_c
      (fun s z hs ↦ hasDerivAt_nonlinearSource μ hp w hs z) ht y).const_mul (epdConst lam))
    have hd' := hd.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ doubleConv_psiNonlin μ p w t z)
    exact hd'.deriv
  have hdr2_val : deriv (deriv (fun y ↦ psiNonlin μ p w t y)) r = epdConst lam * Irr (t, r) := by
    rw [hdr1_eq]
    exact ((doubleConv_K_Gr_hasDerivAt_r μ hp w ht r).const_mul (epdConst lam)).deriv
  have hKσGr_eq : doubleConv Kσ Gr t r =
      -(∫ s in (1 : ℝ)..t, Kσ t s (t - s) * (G s (r - t + s) + G s (r + t - s))) +
        doubleConv Kσσ G t r := by
    dsimp only [doubleConv]
    have hi1 : IntervalIntegrable
        (fun s ↦ -(Kσ t s (t - s) * (G s (r - t + s) + G s (r + t - s)))) volume 1 t := by
      have hm1 : MapsTo (fun s : ℝ ↦ (t, (s, t - s))) (Set.Icc 1 t)
          { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } :=
        fun s hs ↦ ⟨by linarith, by linarith [hs.1], by
          change (t - s) ^ 2 < t ^ 2 + s ^ 2; nlinarith [hs.1]⟩
      have hKσ_sl : ContinuousOn (fun s : ℝ ↦ Kσ t s (t - s)) (Set.Icc 1 t) :=
        hKσ_c.comp (by fun_prop : Continuous fun s : ℝ ↦ (t, (s, t - s))).continuousOn hm1
      have hGm_sl : ContinuousOn (fun s : ℝ ↦ G s (r - t + s)) (Set.Icc 1 t) :=
        hG_c.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, r - t + s)).continuousOn
          fun _ hs ↦ ⟨hs.1, trivial⟩
      have hGp_sl : ContinuousOn (fun s : ℝ ↦ G s (r + t - s)) (Set.Icc 1 t) :=
        hG_c.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, r + t - s)).continuousOn
          fun _ hs ↦ ⟨hs.1, trivial⟩
      exact ii_of_contOn_Icc ht (hKσ_sl.mul (hGm_sl.add hGp_sl)).neg
    have hi2 : IntervalIntegrable (fun s ↦ convSigma Kσσ G t s r) volume 1 t :=
      ii_of_contOn_Icc ht <| (convSigma_continuousOn (K₂ := Kσσ) hKσσ_c hG_c).comp
        (by fun_prop : Continuous fun s : ℝ ↦ (t, (s, r))).continuousOn
        fun _ hs ↦ ⟨ht, hs.1⟩
    have hcongr : (∫ s in (1 : ℝ)..t, convSigma Kσ Gr t s r) =
        ∫ s in (1 : ℝ)..t,
          (-(Kσ t s (t - s) * (G s (r - t + s) + G s (r + t - s))) + convSigma Kσσ G t s r) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs
        have hibp := convSigma_ibp_Gr μ hp w hKσ_c hKσσ_c
          (fun τ s' σ hτ hs' hσ ↦ (hK_ders τ s' σ ⟨hτ, hs', hσ⟩).2.2.2) hs.1 hs.2 r
        have hKσ_odd : deriv (fun y ↦ epdKernel lam t s y) (-(t - s)) =
            -deriv (fun y ↦ epdKernel lam t s y) (t - s) := deriv_epdKernel_neg lam t s (t - s)
        rw [hKσ_odd] at hibp
        dsimp only [Kσ, Kσσ, G, Gr] at hibp ⊢
        linarith
    rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_neg]
  have hpde_I : Itt (t, r) - Irr (t, r) - lam * (lam + 1) / t ^ 2 * I (t, r) =
      2 * (4 : ℝ) ^ lam * G t r := by
    have hbd_zero : (∫ s in (1 : ℝ)..t, Kt t s (t - s) * (G s (r - t + s) + G s (r + t - s))) +
        ∫ s in (1 : ℝ)..t, Kσ t s (t - s) * (G s (r - t + s) + G s (r + t - s)) = 0 := by
      have hi_fn : ∀ A : ℝ → ℝ → ℝ → ℝ,
          ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ A q.1 q.2.1 q.2.2)
            { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } →
          IntervalIntegrable (fun s ↦ A t s (t - s) * (G s (r - t + s) + G s (r + t - s)))
            volume 1 t := fun A hA ↦ by
        have hm1 : MapsTo (fun s : ℝ ↦ (t, (s, t - s))) (Set.Icc 1 t)
            { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } :=
          fun s hs ↦ ⟨by linarith, by linarith [hs.1], by
            change (t - s) ^ 2 < t ^ 2 + s ^ 2; nlinarith [hs.1]⟩
        have hA_sl : ContinuousOn (fun s : ℝ ↦ A t s (t - s)) (Set.Icc 1 t) :=
          hA.comp (by fun_prop : Continuous fun s : ℝ ↦ (t, (s, t - s))).continuousOn hm1
        have hGm_sl : ContinuousOn (fun s : ℝ ↦ G s (r - t + s)) (Set.Icc 1 t) :=
          hG_c.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, r - t + s)).continuousOn
            fun _ hs ↦ ⟨hs.1, trivial⟩
        have hGp_sl : ContinuousOn (fun s : ℝ ↦ G s (r + t - s)) (Set.Icc 1 t) :=
          hG_c.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, r + t - s)).continuousOn
            fun _ hs ↦ ⟨hs.1, trivial⟩
        exact ii_of_contOn_Icc ht (hA_sl.mul (hGm_sl.add hGp_sl))
      rw [← intervalIntegral.integral_add (hi_fn Kt hKt_c) (hi_fn Kσ hKσ_c)]
      refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le ht] at hs
      have hz := hK_bd_sum t s (by linarith) (by linarith [hs.1])
      linear_combination (G s (r - t + s) + G s (r + t - s)) * hz
    have hint_zero : doubleConv Ktt G t r - doubleConv Kσσ G t r -
        lam * (lam + 1) / t ^ 2 * doubleConv (epdKernel lam) G t r = 0 := by
      have hi_dc : ∀ A : ℝ → ℝ → ℝ → ℝ,
          ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ A q.1 q.2.1 q.2.2)
            { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } →
          IntervalIntegrable (fun s ↦ convSigma A G t s r) volume 1 t := fun A hA ↦
        ii_of_contOn_Icc ht <| (convSigma_continuousOn (K₂ := A) hA hG_c).comp
          (by fun_prop : Continuous fun s : ℝ ↦ (t, (s, r))).continuousOn
          fun _ hs ↦ ⟨ht, hs.1⟩
      dsimp only [doubleConv]
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hi_dc Ktt hKtt_c) (hi_dc Kσσ hKσσ_c),
        ← intervalIntegral.integral_sub ((hi_dc Ktt hKtt_c).sub (hi_dc Kσσ hKσσ_c))
          ((hi_dc (epdKernel lam) hK_c).const_mul _)]
      refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le ht] at hs
      have hi_σ : ∀ A : ℝ → ℝ → ℝ → ℝ,
          ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ A q.1 q.2.1 q.2.2)
            { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } →
          IntervalIntegrable (fun σ ↦ A t s σ * G s (r - σ)) volume (-(t - s)) (t - s) :=
        fun A hA ↦ by
          have hle : -(t - s) ≤ t - s := by linarith [hs.2]
          have hm : MapsTo (fun σ : ℝ ↦ (t, (s, σ))) (Set.Icc (-(t - s)) (t - s))
              { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } := fun σ hσ ↦ by
            have hsq : σ ^ 2 ≤ (t - s) ^ 2 := by
              rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hσ) 2
            exact ⟨by linarith, by linarith [hs.1], by
              change σ ^ 2 < t ^ 2 + s ^ 2; nlinarith [hs.1]⟩
          have hc := (hA.comp (by fun_prop : Continuous fun σ : ℝ ↦ (t, (s, σ))).continuousOn
            hm).mul (hG_c.comp (by fun_prop : Continuous fun σ : ℝ ↦ (s, r - σ)).continuousOn
              fun _ _ ↦ ⟨hs.1, trivial⟩)
          exact ii_of_contOn_Icc hle hc
      dsimp only [convSigma]
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hi_σ Ktt hKtt_c) (hi_σ Kσσ hKσσ_c),
        ← intervalIntegral.integral_sub ((hi_σ Ktt hKtt_c).sub (hi_σ Kσσ hKσσ_c))
          ((hi_σ (epdKernel lam) hK_c).const_mul _)]
      refine (intervalIntegral.integral_congr fun σ hσ ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by linarith [hs.2])] at hσ
      have hsq : σ ^ 2 < t ^ 2 + s ^ 2 := by
        have h1 : σ ^ 2 ≤ (t - s) ^ 2 := by
          rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hσ) 2
        nlinarith [hs.1]
      have hpde_K := epdKernel_pde_t_of_sq_lt lam (by linarith) (by linarith [hs.1]) hsq
      have hKtt_eq : Ktt t s σ = deriv (deriv (fun τ ↦ epdKernel lam τ s σ)) t := rfl
      have hKσσ_eq : Kσσ t s σ = deriv (deriv (fun y ↦ epdKernel lam t s y)) σ := rfl
      rw [hKtt_eq, hKσσ_eq]
      change (deriv (deriv (fun τ ↦ epdKernel lam τ s σ)) t * G s (r - σ) -
          deriv (deriv (fun y ↦ epdKernel lam t s y)) σ * G s (r - σ) -
          lam * (lam + 1) / t ^ 2 * (epdKernel lam t s σ * G s (r - σ))) = 0
      linear_combination G s (r - σ) * hpde_K
    dsimp only [Itt, Irr, I]
    rw [hKσGr_eq]
    linear_combination hbd_zero + hint_zero
  rw [hdt2_val, hdr2_val, doubleConv_psiNonlin μ p w t r]
  dsimp only [lam, I, G] at hpde_I ⊢
  calc epdConst (liouvilleLambda μ) * Itt (t, r) -
        epdConst (liouvilleLambda μ) * Irr (t, r) -
        liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 *
          (epdConst (liouvilleLambda μ) * doubleConv (epdKernel (liouvilleLambda μ))
            (nonlinearSource μ p w) t r)
      = epdConst (liouvilleLambda μ) *
          (Itt (t, r) - Irr (t, r) -
            liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 *
              doubleConv (epdKernel (liouvilleLambda μ)) (nonlinearSource μ p w) t r) := by ring
    _ = epdConst (liouvilleLambda μ) * (2 * (4 : ℝ) ^ (liouvilleLambda μ) *
          nonlinearSource μ p w t r) := by rw [hpde_I]
    _ = (2 * epdConst (liouvilleLambda μ) * (4 : ℝ) ^ (liouvilleLambda μ)) *
          nonlinearSource μ p w t r := by ring
    _ = nonlinearSource μ p w t r := by
        rw [two_mul_epdConst_mul_four_rpow, one_mul]

/-- Right time differentiability of `s ↦ (T w)(s, 0)` at `s = 1` with derivative `0`. -/
theorem nonlinOp_zero_hasDerivWithinAt_one {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 1 < p)
    (w : WeightedRadialSpace κ) :
    HasDerivWithinAt (fun s ↦ nonlinOp μ p w s 0) 0 (Set.Ici 1) 1 := by
  let lam := liouvilleLambda μ
  obtain ⟨hK_c, _, _, _, _, _, _, _⟩ := epdKernel_derivs_triple lam
  have hp0 : 0 ≤ p := by linarith
  let Gr : ℝ → ℝ → ℝ := fun s y ↦ nonlinearSourceDerivR μ p w (s, y)
  have hGr_c : ContinuousOn (Function.uncurry Gr) (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    nonlinearSourceDerivR_continuousOn μ hp w
  have hd := (doubleConv_K_hasDerivWithinAt_t lam hGr_c le_rfl 0).const_mul (epdConst lam)
  simp only [doubleConv, intervalIntegral.integral_same, mul_zero, add_zero] at hd
  have heq : ∀ s ∈ Set.Ici (1 : ℝ),
      nonlinOp μ p w s 0 = epdConst lam * doubleConv (epdKernel lam) Gr s 0 := fun s hs ↦ by
    rw [nonlinOp_def]; simp only [ite_true]
    have hder := ((doubleConv_hasDerivAt_r hK_c (nonlinearSource_continuousOn μ hp0 w) hGr_c
      (fun s' y hs' ↦ hasDerivAt_nonlinearSource μ hp w hs' y) hs 0).const_mul
      (epdConst lam)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ doubleConv_psiNonlin μ p w s y)
    exact hder.deriv
  exact hd.congr heq (heq 1 le_rfl)

/-- Right time differentiability and vanishing time derivative `∂_t(T w)(1, 0) = 0` at `t = 1`. -/
theorem nonlinOp_zero_derivWithin_one {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 1 < p)
    (w : WeightedRadialSpace κ) :
    DifferentiableWithinAt ℝ (fun s ↦ nonlinOp μ p w s 0) (Set.Ici 1) 1 ∧
      derivWithin (fun s ↦ nonlinOp μ p w s 0) (Set.Ici 1) 1 = 0 :=
  have hd := nonlinOp_zero_hasDerivWithinAt_one μ hp w
  ⟨hd.differentiableWithinAt, hd.derivWithin (uniqueDiffOn_Ici 1 1 le_rfl)⟩

end NonlinearPDEVerification

end Papers.arxiv_2608_29258

end
