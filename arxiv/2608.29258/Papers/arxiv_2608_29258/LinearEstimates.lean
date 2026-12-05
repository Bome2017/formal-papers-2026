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
public import Papers.arxiv_2608_29258.KernelEstimates
public import Papers.arxiv_2608_29258.WeightedSpace

import PaperLib.Analysis.Calculus.PlanarPartial
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Weighted Linear Estimates (`arXiv:2608.29258`, Section 3)

Regularity, symmetry, finite speed of propagation, and weighted spacetime estimates for the
homogeneous radial 3D Euler–Poisson–Darboux solution `psiLin` and `wLin`
(`Proposition \ref{prop:linear}`, `\eqref{eq:linear-weighted}`, `\eqref{QQ-29}`), building on
`KernelEstimates`.

## Main declarations

* **Homogeneous linear solution (`psiLin` and `wLin`)**:
  `psiLin_neg`, `psiLin_zero`, `psiLin_smul`, `psiLin_contDiffOn`, `psiLin_eq_zero_of_cone`,
  `psiLin_deriv_formula`, `wLin_even`, `wLin_continuousOn`, `wLin_differentiable_mul`,
  `deriv_mul_wLin`, `wLin_contDiffOn_deriv_mul`, `wLin_eq_zero_of_cone`.
* **Weighted linear estimates (`Proposition \ref{prop:linear}`)**:
  `wLin_unit_weighted_bound`, `weightedVal_wLin_le`, `wLinSpace`, `wLinSpace_apply`,
  `linear_weighted_estimate`.

## Source correspondence

* `Li-XinQ-Yin_F2_.tex`:
  - Section 3:
    * `\label{prop:linear}` (`\eqref{eq:linear-weighted}`, `\eqref{QQ-29}`):
      `wLinSpace`, `linear_weighted_estimate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2608_29258

/-! ### 1. Regularity, Symmetry, and Cone Support of `psiLin` and `wLin` -/

section LinearSolutionProperties

private lemma integral_kernel_neg (t r : ℝ) {K : ℝ → ℝ → ℝ} (hK : ∀ x : ℝ, K t (-x) = K t x)
    {ψ : ℝ → ℝ} (hψ : ∀ x : ℝ, ψ (-x) = -ψ x) :
    (∫ ρ in (-r - t + 1)..(-r + t - 1), K t (-r - ρ) * ψ ρ) =
      -∫ ρ in (r - t + 1)..(r + t - 1), K t (r - ρ) * ψ ρ := by
  have hc : (∫ ρ in (-r - t + 1)..(-r + t - 1), K t (-r - ρ) * ψ ρ) =
      ∫ ρ in (-r - t + 1)..(-r + t - 1), (fun σ ↦ K t (-r + σ) * ψ (-σ)) (-ρ) :=
    intervalIntegral.integral_congr fun ρ _ ↦ by simp [sub_eq_add_neg]
  rw [hc, intervalIntegral.integral_comp_neg (f := fun σ ↦ K t (-r + σ) * ψ (-σ)),
    show -(-r + t - 1) = r - t + 1 by ring, show -(-r - t + 1) = r + t - 1 by ring]
  simp only [show ∀ σ : ℝ, -r + σ = -(r - σ) from fun σ ↦ by ring, hK, hψ, mul_neg,
    intervalIntegral.integral_neg]

/-- Odd symmetry of `ψ_lin(t, ·)` for radially symmetric initial data. -/
theorem psiLin_neg {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu₀ : Function.IsRadial u₀)
    (hu₁ : Function.IsRadial u₁) (μ ε t r : ℝ) :
    psiLin μ u₀ u₁ ε t (-r) = -psiLin μ u₀ u₁ ε t r := by
  rw [psiLin_def, psiLin_def,
    integral_kernel_neg t r (epdK0_neg (liouvilleLambda μ) t) (psiZero_neg_of_isRadial hu₀),
    integral_kernel_neg t r (epdK1_neg (liouvilleLambda μ) t)
      (psiOne_neg_of_isRadial hu₀ hu₁ μ),
    show -r + t - 1 = -(r - t + 1) by ring, psiZero_neg_of_isRadial hu₀,
    show -r - t + 1 = -(r + t - 1) by ring, psiZero_neg_of_isRadial hu₀]
  ring

/-- Vanishing of `ψ_lin(t, 0)` for radially symmetric initial data. -/
theorem psiLin_zero {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu₀ : Function.IsRadial u₀)
    (hu₁ : Function.IsRadial u₁) (μ ε t : ℝ) :
    psiLin μ u₀ u₁ ε t 0 = 0 := by
  have h := psiLin_neg hu₀ hu₁ μ ε t 0; rw [neg_zero] at h; linarith

/-- Linearity of `ψ_lin` in the amplitude parameter `ε`. -/
theorem psiLin_smul (μ : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε t r : ℝ) :
    psiLin μ u₀ u₁ ε t r = ε * psiLin μ u₀ u₁ 1 t r := by
  rw [psiLin_def, psiLin_def]; ring

private lemma contDiffOn_kernel_conv_Ioi {K : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hK : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < p.1 ^ 2 + 1 })
    (hψ : ContDiff ℝ ∞ ψ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ∫ ρ in (p.2 - p.1 + 1)..(p.2 + p.1 - 1),
      K p.1 (p.2 - ρ) * ψ ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let W : Set ((ℝ × ℝ) × ℝ) :=
    { q : (ℝ × ℝ) × ℝ | 0 < q.1.1 ∧ (-(q.1.1 - 1) * (2 * q.2 - 1)) ^ 2 < q.1.1 ^ 2 + 1 }
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
      (isOpen_lt (((((continuous_fst.comp continuous_fst).sub continuous_const).neg).mul
        ((continuous_const.mul continuous_snd).sub continuous_const)).pow 2)
        (((continuous_fst.comp continuous_fst).pow 2).add continuous_const))
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    K q.1.1 (-(q.1.1 - 1) * (2 * q.2 - 1)) * ψ (q.1.2 + (q.1.1 - 1) * (2 * q.2 - 1))
  let g₁ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ (q.1.1, -(q.1.1 - 1) * (2 * q.2 - 1))
  let g₂ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.2 + (q.1.1 - 1) * (2 * q.2 - 1)
  have hg₁ : ContDiff ℝ ∞ g₁ := (contDiff_fst.comp contDiff_fst).prodMk
    ((((contDiff_fst.comp contDiff_fst).sub contDiff_const).neg).mul
      ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  have hg₂ : ContDiff ℝ ∞ g₂ := (contDiff_snd.comp contDiff_fst).add
    (((contDiff_fst.comp contDiff_fst).sub contDiff_const).mul
      ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  have hF_cd : ContDiffOn ℝ ∞ F W :=
    (hK.comp hg₁.contDiffOn fun _ hq ↦ hq).mul (hψ.comp hg₂).contDiffOn
  have hUW : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), ∀ θ : unitInterval,
      (p, (θ : ℝ)) ∈ W := by
    rintro ⟨t, r⟩ ⟨ht, -⟩ θ
    have hθ : |2 * (θ : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩
    have hsq : (-(t - 1) * (2 * (θ : ℝ) - 1)) ^ 2 ≤ (t - 1) ^ 2 := by
      rw [mul_pow, neg_sq]
      have hle1 : (2 * (θ : ℝ) - 1) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (2 * (θ : ℝ) - 1)]
      nlinarith [sq_nonneg (t - 1)]
    exact ⟨ht, by nlinarith [show 0 < t from ht]⟩
  have hint_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ ∫ θ : unitInterval, (1 : ℝ) • F (p, (θ : ℝ)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn
      (integrable_const (1 : ℝ)) continuous_subtype_val hW_open hF_cd hUW
  refine (((contDiff_const (c := (2 : ℝ))).mul
      (contDiff_fst.sub (contDiff_const (c := (1 : ℝ))))).contDiffOn.mul
      hint_cd).congr fun ⟨t, r⟩ _ ↦ ?_
  have hunit : (∫ θ : unitInterval, (1 : ℝ) • F ((t, r), (θ : ℝ))) =
      ∫ θ in (0 : ℝ)..1, F ((t, r), θ) := by
    simp only [one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc]
  rw [hunit]
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (f := fun ρ ↦ K t (r - ρ) * ψ ρ) (a := (0 : ℝ)) (b := 1) (2 * (t - 1)) (r - t + 1)
  rw [smul_eq_mul, mul_zero, zero_add,
    show 2 * (t - 1) * 1 + (r - t + 1) = r + t - 1 by ring] at hsub
  rw [← hsub]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only [F]
  rw [show 2 * (t - 1) * θ + (r - t + 1) = r + (t - 1) * (2 * θ - 1) by ring,
    show r - (r + (t - 1) * (2 * θ - 1)) = -(t - 1) * (2 * θ - 1) by ring]

private lemma psiLin_contDiffOn_Ioi (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁) (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ psiLin μ u₀ u₁ ε p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let lam := liouvilleLambda μ
  obtain ⟨hK1_cd, hK0_cd⟩ := epdK_contDiffOn lam
  have hψ₀ := psiZero_contDiff hu₀
  have hψ₁ := psiOne_contDiff hu₀ hu₁ μ
  have hterm0 : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ ε / 2 * (psiZero u₀ (p.2 + p.1 - 1) + psiZero u₀ (p.2 - p.1 + 1)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (contDiff_const.mul ((hψ₀.comp (by fun_prop)).add (hψ₀.comp (by fun_prop)))).contDiffOn
  have hconv0 := (contDiff_const (c := ε * epdConst lam)).contDiffOn.mul
    (contDiffOn_kernel_conv_Ioi (K := epdK0 lam) hK0_cd hψ₀)
  have hconv1 := (contDiff_const (c := ε * epdConst lam)).contDiffOn.mul
    (contDiffOn_kernel_conv_Ioi (K := epdK1 lam) hK1_cd hψ₁)
  exact ((hterm0.add hconv0).add hconv1).congr fun p _ ↦ psiLin_def μ u₀ u₁ ε p.1 p.2

/-- Joint `C^∞` smoothness of `(t, r) ↦ ψ_lin(t, r)` on `[1, ∞) × ℝ`. -/
theorem psiLin_contDiffOn (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁) (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ psiLin μ u₀ u₁ ε p.1 p.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
  (psiLin_contDiffOn_Ioi μ hu₀ hu₁ ε).mono
    (Set.prod_mono (fun _ (ht : (1 : ℝ) ≤ _) ↦ lt_of_lt_of_le one_pos ht) Subset.rfl)

/-- Finite speed of propagation for `ψ_lin`: `ψ_lin(t, r) = 0` for `t ≥ 1` and `|r| > t`. -/
theorem psiLin_eq_zero_of_cone (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : Continuous u₀) (hu₁ : Continuous u₁)
    (hsupp₀ : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hsupp₁ : tsupport u₁ ⊆ Metric.closedBall 0 1)
    (ε : ℝ) {t r : ℝ} (ht : 1 ≤ t) (hr : t < |r|) :
    psiLin μ u₀ u₁ ε t r = 0 := by
  have hbd : ∀ ρ ∈ Set.uIcc (r - t + 1) (r + t - 1), 1 < |ρ| := fun ρ hρ ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hρ
    rcases lt_abs.mp hr with hr_pos | hr_neg
    · exact lt_abs.mpr (Or.inl (by linarith [hρ.1]))
    · exact lt_abs.mpr (Or.inr (by linarith [hρ.2]))
  have hi0 : (∫ ρ in (r - t + 1)..(r + t - 1),
      epdK0 (liouvilleLambda μ) t (r - ρ) * psiZero u₀ ρ) = 0 := by
    rw [intervalIntegral.integral_congr fun ρ hρ ↦ by
      rw [psiZero_eq_zero_of_one_le_abs hu₀ hsupp₀ (hbd ρ hρ).le, mul_zero],
      intervalIntegral.integral_zero]
  have hi1 : (∫ ρ in (r - t + 1)..(r + t - 1),
      epdK1 (liouvilleLambda μ) t (r - ρ) * psiOne u₀ u₁ μ ρ) = 0 := by
    rw [intervalIntegral.integral_congr fun ρ hρ ↦ by
      rw [psiOne_eq_zero_of_one_le_abs hu₀ hu₁ hsupp₀ hsupp₁ μ (hbd ρ hρ).le, mul_zero],
      intervalIntegral.integral_zero]
  rw [psiLin_def,
    psiZero_eq_zero_of_one_le_abs hu₀ hsupp₀ (hbd _ Set.right_mem_uIcc).le,
    psiZero_eq_zero_of_one_le_abs hu₀ hsupp₀ (hbd _ Set.left_mem_uIcc).le, hi0, hi1]
  ring

private lemma hasDerivAt_kernel_conv {K : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hK : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < p.1 ^ 2 + 1 })
    (hψ : Continuous ψ) {t r : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun y ↦ ∫ ρ in (y - t + 1)..(y + t - 1), K t (y - ρ) * ψ ρ)
      (K t (1 - t) * ψ (r + t - 1) - K t (t - 1) * ψ (r - t + 1) +
        ∫ ρ in (r - t + 1)..(r + t - 1), deriv (fun z ↦ K t z) (r - ρ) * ψ ρ) r := by
  let δ : ℝ := 1 / 4; let A : ℝ := r - t + 1 - δ; let B : ℝ := r + t - 1 + δ
  have hK_slice : ContDiffOn ℝ ∞ (K t) { z : ℝ | z ^ 2 < t ^ 2 + 1 } :=
    hK.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz ↦ ⟨by linarith, hz⟩
  have hK_deriv_cont : ContinuousOn (fun z ↦ deriv (K t) z) { z : ℝ | z ^ 2 < t ^ 2 + 1 } :=
    (hK_slice.deriv_of_isOpen (isOpen_lt (continuous_pow 2) continuous_const)
      (m := ∞) (by simp)).continuousOn
  have hmem_dom : ∀ ρ ∈ Set.Icc A B, ∀ y ∈ Set.Icc (r - δ) (r + δ),
      (y - ρ) ^ 2 < t ^ 2 + 1 := fun ρ hρ y hy ↦ by
    dsimp only [A, B, δ] at hρ hy
    have hsq : (y - ρ) ^ 2 ≤ (t - 1 / 2) ^ 2 := by
      have : |y - ρ| ≤ t - 1 / 2 := abs_le.mpr ⟨by linarith [hρ.2, hy.1], by linarith [hρ.1, hy.2]⟩
      rw [← sq_abs (y - ρ)]; gcongr
    nlinarith
  have hF_cont : ContinuousOn (Function.uncurry fun ρ y ↦ K t (y - ρ) * ψ ρ)
      (Set.Icc A B ×ˢ Set.Icc (r - δ) (r + δ)) :=
    (hK_slice.continuousOn.comp (continuous_snd.sub continuous_fst).continuousOn
      fun (q : ℝ × ℝ) (hq : q ∈ Set.Icc A B ×ˢ Set.Icc (r - δ) (r + δ)) ↦
        hmem_dom q.1 hq.1 q.2 hq.2).mul (hψ.comp continuous_fst).continuousOn
  have hFt_cont : ContinuousOn (Function.uncurry fun ρ y ↦ deriv (fun z ↦ K t z) (y - ρ) * ψ ρ)
      (Set.Icc A B ×ˢ Set.Icc (r - δ) (r + δ)) :=
    (hK_deriv_cont.comp (continuous_snd.sub continuous_fst).continuousOn
      fun (q : ℝ × ℝ) (hq : q ∈ Set.Icc A B ×ˢ Set.Icc (r - δ) (r + δ)) ↦
        hmem_dom q.1 hq.1 q.2 hq.2).mul (hψ.comp continuous_fst).continuousOn
  have hderiv : ∀ ρ ∈ Set.Icc A B, ∀ y ∈ Set.Icc (r - δ) (r + δ),
      HasDerivAt (fun τ ↦ K t (τ - ρ) * ψ ρ) (deriv (fun z ↦ K t z) (y - ρ) * ψ ρ) y := by
    intro ρ hρ y hy; have hz := hmem_dom ρ hρ y hy
    have hdK := ((hK_slice.differentiableOn (by simp) (y - ρ) hz).differentiableAt
      ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hz)).hasDerivAt
    simpa [Function.comp_def, mul_one] using
      (hdK.comp y ((hasDerivAt_id y).sub_const ρ)).mul_const (ψ ρ)
  have hnhds : ∀ᶠ y in 𝓝 r, y ∈ Set.Ioo (r - δ) (r + δ) :=
    isOpen_Ioo.mem_nhds ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hr_mem : ∀ᶠ y in 𝓝 r, y - t + 1 ∈ Set.Icc A B := by
    filter_upwards [hnhds] with y hy
    dsimp only [A, B, δ] at hy ⊢; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hs_mem : ∀ᶠ y in 𝓝 r, y + t - 1 ∈ Set.Icc A B := by
    filter_upwards [hnhds] with y hy
    dsimp only [A, B, δ] at hy ⊢; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
    (A := A) (B := B) (δ := δ) (t₀ := r) (r' := 1) (s' := 1) (by norm_num [δ])
    hF_cont hFt_cont hderiv hr_mem hs_mem
    (by simpa using ((hasDerivAt_id r).sub_const t).add_const 1)
    (by simpa using ((hasDerivAt_id r).add_const t).sub_const 1)
  refine hleib.congr_deriv ?_
  rw [show r - (r + t - 1) = 1 - t by ring, show r - (r - t + 1) = t - 1 by ring]; ring

/-- Derivative representation `\eqref{YHC-07}` for `∂_r ψ_lin(t, r)` when `t ≥ 1`. -/
theorem psiLin_deriv_formula (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁) (ε : ℝ) {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    let lam := liouvilleLambda μ
    let c := epdConst lam
    let ψ₀ := psiZero u₀
    let ψ₁ := psiOne u₀ u₁ μ
    HasDerivAt (fun y ↦ psiLin μ u₀ u₁ ε t y)
      (ε / 2 * (deriv ψ₀ (r + t - 1) + deriv ψ₀ (r - t + 1)) +
        ε * c * (epdK0 lam t (1 - t) * ψ₀ (r + t - 1) -
          epdK0 lam t (t - 1) * ψ₀ (r - t + 1) +
          ∫ ρ in (r - t + 1)..(r + t - 1), deriv (fun z ↦ epdK0 lam t z) (r - ρ) * ψ₀ ρ) +
        ε * c * (epdK1 lam t (1 - t) * ψ₁ (r + t - 1) -
          epdK1 lam t (t - 1) * ψ₁ (r - t + 1) +
          ∫ ρ in (r - t + 1)..(r + t - 1), deriv (fun z ↦ epdK1 lam t z) (r - ρ) * ψ₁ ρ))
      r := by
  let lam := liouvilleLambda μ
  obtain ⟨hK1_cd, hK0_cd⟩ := epdK_contDiffOn lam
  have hψ₀ := psiZero_contDiff hu₀
  have hψ₁ := psiOne_contDiff hu₀ hu₁ μ
  have hd_p : HasDerivAt (fun y ↦ psiZero u₀ (y + t - 1)) (deriv (psiZero u₀) (r + t - 1)) r := by
    simpa [Function.comp_def, add_sub_assoc] using
      ((hψ₀.differentiable (by simp) _).hasDerivAt).comp r ((hasDerivAt_id r).add_const (t - 1))
  have hd_m : HasDerivAt (fun y ↦ psiZero u₀ (y - t + 1)) (deriv (psiZero u₀) (r - t + 1)) r := by
    simpa [Function.comp_def, show ∀ y : ℝ, y - (t - 1) = y - t + 1 from fun y ↦ by ring] using
      ((hψ₀.differentiable (by simp) _).hasDerivAt).comp r ((hasDerivAt_id r).sub_const (t - 1))
  exact ((((hd_p.add hd_m).const_mul (ε / 2)).add
      ((hasDerivAt_kernel_conv hK0_cd hψ₀.continuous ht (r := r)).const_mul (ε * epdConst lam))).add
      ((hasDerivAt_kernel_conv hK1_cd hψ₁.continuous ht (r := r)).const_mul
        (ε * epdConst lam))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simpa only [Pi.add_apply] using psiLin_def μ u₀ u₁ ε t y)

/-- Evenness of `w_lin(t, ·)` in `r` for radially symmetric initial data. -/
theorem wLin_even {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu₀ : Function.IsRadial u₀)
    (hu₁ : Function.IsRadial u₁) (μ ε t r : ℝ) :
    wLin μ u₀ u₁ ε t (-r) = wLin μ u₀ u₁ ε t r := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [wLin_of_ne_zero μ u₀ u₁ ε t (neg_ne_zero.mpr hr), wLin_of_ne_zero μ u₀ u₁ ε t hr,
      psiLin_neg hu₀ hu₁]; ring

private lemma wLin_eq_hadamard {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (μ ε : ℝ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    wLin μ u₀ u₁ ε t r = ∫ θ in (0 : ℝ)..1, deriv (fun y ↦ psiLin μ u₀ u₁ ε t y) (θ * r) := by
  by_cases hr : r = 0
  · subst hr
    rw [wLin_def]; simp only [ite_true, mul_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, one_mul]
  · rw [wLin_of_ne_zero μ u₀ u₁ ε t hr]
    have hslice : ContDiff ℝ ∞ (fun y ↦ psiLin μ u₀ u₁ ε t y) := by
      rw [← contDiffOn_univ]
      exact (psiLin_contDiffOn_Ioi μ hu₀ hu₁ ε).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (s := Set.univ) fun y _ ↦ ⟨ht, trivial⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (hslice.differentiable (by simp) y).hasDerivAt)
      ((hslice.continuous_deriv (by simp)).intervalIntegrable 0 r)
    rw [psiLin_zero hu₀r hu₁r, sub_zero] at hftc
    have hcomp := intervalIntegral.smul_integral_comp_mul_add
      (f := fun y ↦ deriv (fun z ↦ psiLin μ u₀ u₁ ε t z) y) (a := (0 : ℝ)) (b := 1) r 0
    simp only [smul_eq_mul, mul_zero, mul_one, add_zero] at hcomp
    rw [hftc] at hcomp; rw [← hcomp]; field_simp [hr]

/-- Joint continuity (in fact `C^∞` smoothness) of `w_lin` on `[1, ∞) × ℝ`. -/
theorem wLin_continuousOn (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁) (ε : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ wLin μ u₀ u₁ ε p.1 p.2) (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  let U : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let G : ℝ × ℝ → ℝ := partialSnd (fun p : ℝ × ℝ ↦ psiLin μ u₀ u₁ ε p.1 p.2)
  have hG_cd : ContDiffOn ℝ ∞ G U :=
    (psiLin_contDiffOn_Ioi μ hu₀ hu₁ ε).partialSnd (isOpen_Ioi.prod isOpen_univ)
  have hG_cont : ContinuousOn G U := hG_cd.continuousOn
  intro p₀ hp₀
  rcases p₀ with ⟨t₀, r₀⟩
  have ht₀ : 1 ≤ t₀ := hp₀.1
  let K : Set (ℝ × (ℝ × ℝ)) :=
    Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (1 / 2 : ℝ) (t₀ + 1 / 2) ×ˢ Set.Icc (-(|r₀| + 1)) (|r₀| + 1))
  let H : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ G (q.2.1, q.1 * q.2.2)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hH_cont : ContinuousOn H K :=
    hG_cont.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.mul (continuous_snd.comp continuous_snd))).continuousOn
      fun q hq ↦ ⟨lt_of_lt_of_le (by norm_num) hq.2.1.1, trivial⟩
  have hunif :=
    Metric.uniformContinuousOn_iff.mp (hK_comp.uniformContinuousOn_of_continuous hH_cont)
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (η / 2) (half_pos hη)
  refine ⟨min (1 / 2) δ, lt_min (by norm_num) hδ_pos, fun p hp hdist ↦ ?_⟩
  have hp_mem : p ∈ Set.Icc (1 / 2 : ℝ) (t₀ + 1 / 2) ×ˢ Set.Icc (-(|r₀| + 1)) (|r₀| + 1) := by
    have h1 : |p.1 - t₀| < 1 / 2 := by
      have := lt_of_lt_of_le hdist (min_le_left _ _)
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at this
      exact this.1
    have h2 : |p.2 - r₀| < 1 / 2 := by
      have := lt_of_lt_of_le hdist (min_le_left _ _)
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at this
      exact this.2
    rw [abs_lt] at h1
    have hr_bd : |p.2| ≤ |r₀| + 1 := by
      calc |p.2| = |(p.2 - r₀) + r₀| := by ring_nf
        _ ≤ |p.2 - r₀| + |r₀| := abs_add_le _ _
        _ ≤ |r₀| + 1 := by linarith
    exact ⟨⟨by linarith [hp.1], by linarith⟩, abs_le.mp hr_bd⟩
  have hp₀_mem : (t₀, r₀) ∈
      Set.Icc (1 / 2 : ℝ) (t₀ + 1 / 2) ×ˢ Set.Icc (-(|r₀| + 1)) (|r₀| + 1) :=
    ⟨⟨by linarith, by linarith⟩, abs_le.mp (by linarith [abs_nonneg r₀])⟩
  have hw_eq : ∀ q : ℝ × ℝ, 1 ≤ q.1 →
      wLin μ u₀ u₁ ε q.1 q.2 = ∫ θ in (0 : ℝ)..1, H (θ, q) := fun q hq ↦ by
    rw [wLin_eq_hadamard hu₀ hu₁ hu₀r hu₁r μ ε (lt_of_lt_of_le one_pos hq) q.2]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [H, G]; rw [partialSnd_def]
  have hint : ∀ q ∈ Set.Icc (1 / 2 : ℝ) (t₀ + 1 / 2) ×ˢ Set.Icc (-(|r₀| + 1)) (|r₀| + 1),
      IntervalIntegrable (fun θ ↦ H (θ, q)) volume 0 1 := fun q hq ↦ by
    have hcont_θ : ContinuousOn (fun θ ↦ H (θ, q)) (Set.Icc 0 1) :=
      hH_cont.comp (continuousOn_id.prodMk continuousOn_const) fun θ hθ ↦ ⟨hθ, hq⟩
    rw [← Set.uIcc_of_le zero_le_one] at hcont_θ
    exact hcont_θ.intervalIntegrable
  rw [Real.dist_eq, hw_eq p hp.1, hw_eq (t₀, r₀) ht₀,
    ← intervalIntegral.integral_sub (hint p hp_mem) (hint (t₀, r₀) hp₀_mem)]
  have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) 1, ‖H (θ, p) - H (θ, (t₀, r₀))‖ ≤ η / 2 := fun θ hθ ↦ by
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    have hθIcc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
    have hq_dist : dist (θ, p) (θ, (t₀, r₀)) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg (x := p) (y := (t₀, r₀)))]
      exact lt_of_lt_of_le hdist (min_le_right _ _)
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hδ (θ, p) ⟨hθIcc, hp_mem⟩ (θ, (t₀, r₀)) ⟨hθIcc, hp₀_mem⟩ hq_dist).le
  calc |∫ θ in (0 : ℝ)..1, (H (θ, p) - H (θ, (t₀, r₀)))|
      ≤ η / 2 * |1 - 0| := by
        simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ = η / 2 := by norm_num
    _ < η := half_lt_self hη

private lemma mul_wLin_eq_psiLin {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁) (μ ε t r : ℝ) :
    r * wLin μ u₀ u₁ ε t r = psiLin μ u₀ u₁ ε t r := by
  by_cases hr : r = 0
  · subst hr; rw [zero_mul, psiLin_zero hu₀r hu₁r]
  · rw [wLin_of_ne_zero μ u₀ u₁ ε t hr]; field_simp [hr]

/-- Differentiability of `r ↦ r * w_lin(t, r)` on `ℝ` for every `t ≥ 1`. -/
theorem wLin_differentiable_mul (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁) (ε : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    Differentiable ℝ (fun r ↦ r * wLin μ u₀ u₁ ε t r) := by
  rw [show (fun r ↦ r * wLin μ u₀ u₁ ε t r) = fun r ↦ psiLin μ u₀ u₁ ε t r from
    funext fun r ↦ mul_wLin_eq_psiLin hu₀r hu₁r μ ε t r]
  have hcd := (psiLin_contDiffOn μ hu₀ hu₁ ε).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (s := Set.univ) fun r _ ↦ ⟨ht, trivial⟩
  rw [contDiffOn_univ] at hcd; exact hcd.differentiable (by simp)

/-- Identity `∂_r (r w_lin(t, r)) = ∂_r ψ_lin(t, r)` for all `t, r : ℝ`. -/
theorem deriv_mul_wLin {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁) (μ ε t r : ℝ) :
    deriv (fun y ↦ y * wLin μ u₀ u₁ ε t y) r = deriv (fun y ↦ psiLin μ u₀ u₁ ε t y) r := by
  rw [show (fun y ↦ y * wLin μ u₀ u₁ ε t y) = fun y ↦ psiLin μ u₀ u₁ ε t y from
    funext fun y ↦ mul_wLin_eq_psiLin hu₀r hu₁r μ ε t y]

/-- Joint `C^∞` smoothness of `(t, r) ↦ ∂_r (r w_lin(t, r))` on `[1, ∞) × ℝ`. -/
theorem wLin_contDiffOn_deriv_mul (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁) (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun y ↦ y * wLin μ u₀ u₁ ε p.1 y) p.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  have hps : ContDiffOn ℝ ∞ (partialSnd (fun p : ℝ × ℝ ↦ psiLin μ u₀ u₁ ε p.1 p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (psiLin_contDiffOn_Ioi μ hu₀ hu₁ ε).partialSnd (isOpen_Ioi.prod isOpen_univ)
  have hsub : Set.Ici (1 : ℝ) ×ˢ (Set.univ : Set ℝ) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
    fun p hp ↦ ⟨lt_of_lt_of_le one_pos hp.1, trivial⟩
  refine (hps.mono hsub).congr fun p _ ↦ ?_
  rw [partialSnd_def, deriv_mul_wLin hu₀r hu₁r]

/-- Finite speed of propagation for `w_lin`: `w_lin(t, r) = 0` for `t ≥ 1` and `|r| > t`. -/
theorem wLin_eq_zero_of_cone (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : Continuous u₀) (hu₁ : Continuous u₁)
    (hsupp₀ : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hsupp₁ : tsupport u₁ ⊆ Metric.closedBall 0 1)
    (ε : ℝ) {t r : ℝ} (ht : 1 ≤ t) (hr : t < |r|) :
    wLin μ u₀ u₁ ε t r = 0 := by
  have hr0 : r ≠ 0 := fun h ↦ by subst h; rw [abs_zero] at hr; linarith
  rw [wLin_of_ne_zero μ u₀ u₁ ε t hr0,
    psiLin_eq_zero_of_cone μ hu₀ hu₁ hsupp₀ hsupp₁ ε ht hr, zero_div]

private lemma wLin_smul {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁) (μ ε : ℝ) {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    wLin μ u₀ u₁ ε t r = ε * wLin μ u₀ u₁ 1 t r := by
  by_cases hr : r = 0
  · subst hr; rw [wLin_def, wLin_def]; simp only [ite_true]
    rw [show (fun y ↦ psiLin μ u₀ u₁ ε t y) = fun y ↦ ε * psiLin μ u₀ u₁ 1 t y from
      funext fun y ↦ psiLin_smul μ u₀ u₁ ε t y, deriv_const_mul]
    have hcd := (psiLin_contDiffOn μ hu₀ hu₁ 1).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (s := Set.univ) fun y _ ↦ ⟨ht, trivial⟩
    rw [contDiffOn_univ] at hcd; exact hcd.differentiable (by simp) 0
  · rw [wLin_of_ne_zero μ u₀ u₁ ε t hr, wLin_of_ne_zero μ u₀ u₁ 1 t hr, psiLin_smul]; ring

private lemma deriv_mul_wLin_smul {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁) (μ ε : ℝ) {t : ℝ} (ht : 1 ≤ t)
    (r : ℝ) :
    deriv (fun y ↦ y * wLin μ u₀ u₁ ε t y) r = ε * deriv (fun y ↦ y * wLin μ u₀ u₁ 1 t y) r := by
  rw [show (fun y ↦ y * wLin μ u₀ u₁ ε t y) = fun y ↦ ε * (y * wLin μ u₀ u₁ 1 t y) from
    funext fun y ↦ by rw [mul_wLin_eq_psiLin hu₀r hu₁r, mul_wLin_eq_psiLin hu₀r hu₁r, psiLin_smul],
    deriv_const_mul _ (wLin_differentiable_mul μ hu₀ hu₁ hu₀r hu₁r 1 ht r)]

end LinearSolutionProperties

/-! ### 2. Weighted Linear Estimates (`Proposition \ref{prop:linear}`) -/

section WeightedLinearEstimates

private lemma integral_abs_le_of_vanish {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbd : ∀ x ∈ Set.Icc a b ∩ Set.Icc (-1 : ℝ) 1, |f x| ≤ C₀)
    (hvan : ∀ x : ℝ, 1 ≤ |x| → f x = 0) :
    |∫ x in a..b, f x| ≤ 2 * C₀ := by
  let g : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ C₀
  have hg_int : Integrable g volume := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  have hg_nn : 0 ≤ᵐ[volume] g := Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [g, hx, hC₀]
  have hle : ∀ x ∈ Set.Icc a b, |f x| ≤ g x := fun x hxab ↦ by
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · simpa [g, hx] using hbd x ⟨hxab, hx⟩
    · have h1 : 1 < |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl hx)
      simp [g, hx, hvan x h1.le]
  have hnorm : |∫ x in a..b, f x| ≤ ∫ x in a..b, |f x| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := f) hab
  calc |∫ x in a..b, f x| ≤ ∫ x in a..b, |f x| := hnorm
    _ ≤ ∫ x in a..b, g x := intervalIntegral.integral_mono_on hab
        (hf.abs.mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
        hg_int.intervalIntegrable hle
    _ = ∫ x in Set.Ioc a b, g x := intervalIntegral.integral_of_le hab
    _ ≤ ∫ x, g x := setIntegral_le_integral hg_int hg_nn
    _ = ∫ x in Set.Icc (-1 : ℝ) 1, C₀ := integral_indicator measurableSet_Icc
    _ = 2 * C₀ := by simp [Real.volume_real_Icc]; norm_num

private lemma integral_Icc_cut {f : ℝ → ℝ} {a b : ℝ} (ha : a ≤ -1) (hb : 1 ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hvan : ∀ x : ℝ, 1 ≤ |x| → f x = 0) :
    (∫ x in a..b, f x) = ∫ x in (-1 : ℝ)..1, f x := by
  have hint : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable f volume u v :=
    fun u v hau huv hvb ↦
      (hf.mono (Set.uIcc_of_le huv ▸ Set.Icc_subset_Icc hau hvb)).intervalIntegrable
  have hL : (∫ x in a..(-1 : ℝ), f x) = 0 := by
    rw [intervalIntegral.integral_congr fun x hx ↦ ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le ha] at hx; exact hvan x (le_abs.mpr (Or.inr (by linarith [hx.2])))
  have hR : (∫ x in (1 : ℝ)..b, f x) = 0 := by
    rw [intervalIntegral.integral_congr fun x hx ↦ ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hb] at hx; exact hvan x (le_abs.mpr (Or.inl hx.1))
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint a (-1) le_rfl ha (by linarith)) (hint (-1) 1 ha (by norm_num) hb)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint a 1 le_rfl (by linarith) hb) (hint 1 b (by linarith) hb le_rfl)
  linarith

private lemma epdD_case2_bounds {t r ρ : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hrt : r ≤ t)
    (hB3 : weightB t r < 3) (hρ_lo : r - t + 1 ≤ ρ) (hρ_hi : ρ ≤ r + t - 1)
    (hρ_abs : |ρ| ≤ 1) :
    weightA t r ≤ epdD t 1 (r - ρ) ∧ epdD t 1 (r - ρ) ≤ 6 * weightA t r ∧
      1 ≤ epdQ t 1 (r - ρ) ∧ epdQ t 1 (r - ρ) ≤ 9 / 2 := by
  have hA_pos : 0 < weightA t r := weightA_pos ht hr0
  have hA2 : 2 ≤ weightA t r := by rw [weightA_def]; linarith
  have hA_le_3t : weightA t r ≤ 3 * t := by rw [weightA_def]; linarith
  have hB_ge2 : 2 ≤ weightB t r + ρ := by rw [weightB_def]; linarith
  have hB_le4 : weightB t r + ρ ≤ 4 := by rw [weightB_def] at hB3 ⊢; linarith [(abs_le.mp hρ_abs).2]
  have hρ_bd := abs_le.mp hρ_abs
  have hD_eq : epdD t 1 (r - ρ) = (weightB t r + ρ) * (weightA t r - ρ) := by
    rw [epdD_def, weightB_def, weightA_def]; ring
  have hD_lo : weightA t r ≤ epdD t 1 (r - ρ) := by rw [hD_eq]; nlinarith
  have hD_hi : epdD t 1 (r - ρ) ≤ 6 * weightA t r := by rw [hD_eq]; nlinarith
  have hQ_ge : 1 ≤ epdQ t 1 (r - ρ) := by
    refine epdQ_ge_one (by linarith) one_pos ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ t - 1)]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hQ_le : epdQ t 1 (r - ρ) ≤ 9 / 2 := by
    rw [epdQ_def, mul_one, div_le_iff₀ (by linarith)]; nlinarith
  exact ⟨hD_lo, hD_hi, hQ_ge, hQ_le⟩

private lemma epdD_case1_bounds {t r y : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hB3 : 3 ≤ weightB t r)
    (hy_hi : |y| ≤ r + 1) (hy_sub : t + 1 - |y| ≤ weightB t r + 1) :
    1 / 3 * weightA t r * weightB t r ≤ epdD t 1 y ∧ epdQ t 1 y ≤ weightB t r := by
  have hB_def : 2 ≤ t - r := by rw [weightB_def] at hB3; linarith
  have hA_pos : 0 < weightA t r := weightA_pos ht hr0
  have hB_pos : 0 < weightB t r := by linarith
  have hA_ge2 : 2 ≤ weightA t r := by rw [weightA_def]; linarith
  have hA_le_2t : weightA t r ≤ 2 * t := by rw [weightA_def]; linarith
  have h1 : 2 / 3 * weightB t r ≤ t + 1 - |y| := by rw [weightB_def]; linarith
  have h2 : 1 / 2 * weightA t r ≤ t + 1 + |y| := by rw [weightA_def]; nlinarith [abs_nonneg y]
  have hD_eq : epdD t 1 y = (t + 1 - |y|) * (t + 1 + |y|) := by rw [epdD_def, ← sq_abs y]; ring
  have hD_lo : 1 / 3 * weightA t r * weightB t r ≤ epdD t 1 y := by rw [hD_eq]; nlinarith
  have h3 : t + 1 + |y| ≤ 3 / 2 * weightA t r := by rw [weightA_def]; linarith
  have h4 : t + 1 - |y| ≤ 4 / 3 * weightB t r := by linarith
  have hD_hi : epdD t 1 y ≤ 2 * weightA t r * weightB t r := by
    rw [hD_eq]
    have hnn1 : 0 ≤ t + 1 - |y| := by linarith
    have hnn2 : 0 ≤ t + 1 + |y| := by linarith [abs_nonneg y]
    nlinarith
  exact ⟨hD_lo, by rw [epdQ_def, mul_one, div_le_iff₀ (by linarith)]; nlinarith⟩

private lemma kernel_deriv_contOn_interval {K : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < p.1 ^ 2 + 1 })
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {t r : ℝ} (ht : 1 ≤ t) :
    ContinuousOn (fun ρ ↦ deriv (fun z ↦ K t z) (r - ρ) * ψ ρ)
      (Set.Icc (r - t + 1) (r + t - 1)) := by
  have hK_slice : ContDiffOn ℝ ∞ (K t) { z : ℝ | z ^ 2 < t ^ 2 + 1 } :=
    hK.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz ↦ ⟨by linarith, hz⟩
  have hK_deriv_cont := (hK_slice.deriv_of_isOpen
    (isOpen_lt (continuous_pow 2) continuous_const) (m := ∞) (by simp)).continuousOn
  refine (hK_deriv_cont.comp (continuous_const.sub continuous_id).continuousOn fun ρ hρ ↦ ?_).mul
    hψ.continuousOn
  have h1 : (r - ρ) ^ 2 ≤ (t - 1) ^ 2 := by
    have : |r - ρ| ≤ t - 1 := abs_le.mpr ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
    rw [← sq_abs (r - ρ)]; gcongr
  change (r - ρ) ^ 2 < t ^ 2 + 1
  nlinarith

private lemma kernel_deriv_conv_case1 {K : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    {μ κ CK M t r : ℝ} (hlam0 : 0 < liouvilleLambda μ) (hκ₁ : κ < 2 - liouvilleLambda μ)
    (hCK0 : 0 < CK) (hM0 : 0 < M) (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hB3 : 3 ≤ weightB t r)
    (hK : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < p.1 ^ 2 + 1 })
    (hKd : ∀ y : ℝ, |y| ≤ t - 1 → |deriv (fun z ↦ K t z) y| ≤
      CK * epdQ t 1 y ^ liouvilleLambda μ * (|y| / epdD t 1 y))
    (hψ_cont : Continuous ψ) (hψ_bd : ∀ ρ : ℝ, |ψ ρ| ≤ M)
    (hψ_van : ∀ ρ : ℝ, 1 ≤ |ρ| → ψ ρ = 0) :
    |∫ ρ in (r - t + 1)..(r + t - 1), deriv (fun z ↦ K t z) (r - ρ) * ψ ρ| ≤
      6 * CK * M * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
  let lam := liouvilleLambda μ
  have hA_pos : 0 < weightA t r := weightA_pos ht hr0
  have htr2 : 2 ≤ t - r := by rw [weightB_def] at hB3; linarith
  have hB_ge1 : 1 ≤ weightB t r := by linarith
  have hB_pos : 0 < weightB t r := by linarith
  refine (integral_abs_le_of_vanish (by linarith) (kernel_deriv_contOn_interval hK hψ_cont ht)
    (C₀ := 3 * CK * M * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) (by positivity)
    (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ by simp [hψ_van ρ hρ])).trans_eq (by ring)
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr hρ.2
  have hy_hi : |r - ρ| ≤ r + 1 := (abs_sub r ρ).trans (by linarith [abs_of_nonneg hr0])
  have hy_t1 : |r - ρ| ≤ t - 1 := by linarith
  have hy_sub : t + 1 - |r - ρ| ≤ weightB t r + 1 := by
    have : r - ρ ≤ |r - ρ| := le_abs_self _; rw [weightB_def]; linarith [hρ.2.2]
  have hDQ := epdD_case1_bounds ht hr0 hB3 hy_hi hy_sub
  have hQ_ge : 1 ≤ epdQ t 1 (r - ρ) := epdQ_ge_one (by linarith) one_pos
    (by rwa [abs_of_nonneg (by linarith : 0 ≤ t - 1)])
  have hQ_pos : 0 < epdQ t 1 (r - ρ) := by linarith
  have hD_pos : 0 < epdD t 1 (r - ρ) := lt_of_lt_of_le (by positivity) hDQ.1
  have hQ_rpow : epdQ t 1 (r - ρ) ^ lam ≤ weightB t r ^ lam :=
    Real.rpow_le_rpow hQ_pos.le hDQ.2 hlam0.le
  have hdiv_le : |r - ρ| / epdD t 1 (r - ρ) ≤ (1 + r) / (1 / 3 * weightA t r * weightB t r) :=
    div_le_div₀ (by positivity) (by linarith) (by positivity) hDQ.1
  have hdiv_nn : 0 ≤ |r - ρ| / epdD t 1 (r - ρ) := div_nonneg (abs_nonneg _) hD_pos.le
  have hB_exp : weightB t r ^ (lam - 1) ≤ weightB t r ^ (1 - κ) :=
    Real.rpow_le_rpow_of_exponent_le hB_ge1 (by dsimp only [lam]; linarith)
  rw [abs_mul]
  calc |deriv (fun z ↦ K t z) (r - ρ)| * |ψ ρ|
      ≤ (CK * epdQ t 1 (r - ρ) ^ lam * (|r - ρ| / epdD t 1 (r - ρ))) * M :=
        mul_le_mul (hKd (r - ρ) hy_t1) (hψ_bd ρ) (abs_nonneg _) (by positivity)
    _ ≤ (CK * weightB t r ^ lam * ((1 + r) / (1 / 3 * weightA t r * weightB t r))) * M := by
        gcongr
    _ = 3 * CK * M * (1 + r) * (weightA t r)⁻¹ * (weightB t r ^ lam * (weightB t r)⁻¹) := by
        field_simp [hA_pos.ne', hB_pos.ne']
    _ = 3 * CK * M * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (lam - 1) := by
        rw [← Real.rpow_neg_one (weightB t r), ← Real.rpow_add hB_pos, sub_eq_add_neg]
    _ ≤ 3 * CK * M * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by gcongr

private lemma kernel_deriv_conv_case2 {K : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    {lam CK M t r : ℝ} (hlam0 : 0 < lam) (hCK0 : 0 < CK) (hM0 : 0 < M)
    (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hrt : r ≤ t) (hB3 : weightB t r < 3)
    (hK : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < p.1 ^ 2 + 1 })
    (hKd : ∀ y : ℝ, |y| ≤ t - 1 → |deriv (fun z ↦ K t z) y| ≤
      CK * epdQ t 1 y ^ lam * (|y| / epdD t 1 y))
    (hψ_cont : Continuous ψ) (hψ_bd : ∀ ρ : ℝ, |ψ ρ| ≤ M)
    (hψ_van : ∀ ρ : ℝ, 1 ≤ |ρ| → ψ ρ = 0) :
    |∫ ρ in (r - t + 1)..(r + t - 1), deriv (fun z ↦ K t z) (r - ρ) * ψ ρ| ≤
      2 * CK * (9 / 2 : ℝ) ^ lam * M * ((1 + r) * (weightA t r)⁻¹) := by
  have hA_pos : 0 < weightA t r := weightA_pos ht hr0
  refine (integral_abs_le_of_vanish (by linarith) (kernel_deriv_contOn_interval hK hψ_cont ht)
    (C₀ := CK * (9 / 2 : ℝ) ^ lam * M * ((1 + r) * (weightA t r)⁻¹)) (by positivity)
    (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ by simp [hψ_van ρ hρ])).trans_eq (by ring)
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr hρ.2
  have hDQ := epdD_case2_bounds ht hr0 hrt hB3 hρ.1.1 hρ.1.2 hρ_abs
  have hy_t1 : |r - ρ| ≤ t - 1 := abs_le.mpr ⟨by linarith [hρ.1.2], by linarith [hρ.1.1]⟩
  have hy_bd : |r - ρ| ≤ 1 + r := by linarith [abs_sub r ρ, abs_of_nonneg hr0]
  have hQ_pos : 0 < epdQ t 1 (r - ρ) := by linarith [hDQ.2.2.1]
  have hQ_rpow : epdQ t 1 (r - ρ) ^ lam ≤ (9 / 2 : ℝ) ^ lam :=
    Real.rpow_le_rpow hQ_pos.le hDQ.2.2.2 hlam0.le
  have hD_pos : 0 < epdD t 1 (r - ρ) := lt_of_lt_of_le hA_pos hDQ.1
  have hdiv_nn : 0 ≤ |r - ρ| / epdD t 1 (r - ρ) := div_nonneg (abs_nonneg _) hD_pos.le
  have hdiv : |r - ρ| / epdD t 1 (r - ρ) ≤ (1 + r) * (weightA t r)⁻¹ := by
    rw [← div_eq_mul_inv]; exact div_le_div₀ (by positivity) hy_bd hA_pos hDQ.1
  rw [abs_mul]
  calc |deriv (fun z ↦ K t z) (r - ρ)| * |ψ ρ|
      ≤ (CK * epdQ t 1 (r - ρ) ^ lam * (|r - ρ| / epdD t 1 (r - ρ))) * M :=
        mul_le_mul (hKd (r - ρ) hy_t1) (hψ_bd ρ) (abs_nonneg _) (by positivity)
    _ ≤ (CK * (9 / 2 : ℝ) ^ lam * ((1 + r) * (weightA t r)⁻¹)) * M := by gcongr
    _ = CK * (9 / 2 : ℝ) ^ lam * M * ((1 + r) * (weightA t r)⁻¹) := by ring

private lemma psiLin_deriv_bound_unit {μ κ : ℝ} {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hμ₀ : 2 < μ) (hμ₁ : μ < 3) (hκ₀ : 1 < κ) (hκ₁ : κ < 2 - liouvilleLambda μ)
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀s : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hu₁s : tsupport u₁ ⊆ Metric.closedBall 0 1) :
    ∃ C > 0, ∀ t r : ℝ, 1 ≤ t → 0 ≤ r → r ≤ t →
      |deriv (fun y ↦ psiLin μ u₀ u₁ 1 t y) r| ≤
        C * (1 + r) * (weightA t r)⁻¹ * (weightB t r) ^ (1 - κ) := by
  let lam := liouvilleLambda μ
  have hlam0 : 0 < lam := by dsimp only [lam]; rw [liouvilleLambda_def]; linarith
  have hlam1 : lam < 1 / 2 := by dsimp only [lam]; rw [liouvilleLambda_def]; linarith
  obtain ⟨CK, hCK0, hCK⟩ := epdK0_epdK1_bounds hlam0 hlam1
  obtain ⟨M, hM0, hM⟩ := initial_data_bounds hu₀ hu₁ hu₀s hu₁s μ
  obtain ⟨hK1_cd, hK0_cd⟩ := epdK_contDiffOn lam
  let c := epdConst lam
  have hc0 : 0 < c := epdConst_pos lam
  let ψ₀ := psiZero u₀
  let ψ₁ := psiOne u₀ u₁ μ
  let C₁ : ℝ := 12 * c * CK * M
  let C₂ : ℝ := (3 * M + 12 * c * CK * M + 4 * c * CK * (9 / 2 : ℝ) ^ lam * M) * (3 : ℝ) ^ (κ - 1)
  refine ⟨max C₁ C₂, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t r ht hr0 hrt ↦ ?_⟩
  have hA_pos : 0 < weightA t r := weightA_pos ht hr0
  have hB_pos : 0 < weightB t r := by linarith [one_le_weightB hrt]
  rw [(psiLin_deriv_formula μ hu₀ hu₁ 1 ht r).deriv]
  rcases le_or_gt 3 (weightB t r) with hB3 | hB3
  · have htr2 : 2 ≤ t - r := by rw [weightB_def] at hB3; linarith
    have hrp_ge : 1 ≤ |r + t - 1| := le_abs.mpr (Or.inl (by linarith))
    have hrm_ge : 1 ≤ |r - t + 1| := le_abs.mpr (Or.inr (by linarith))
    rw [deriv_psiZero_eq_zero_of_one_le_abs hu₀ hu₀s hrp_ge,
      deriv_psiZero_eq_zero_of_one_le_abs hu₀ hu₀s hrm_ge,
      psiZero_eq_zero_of_one_le_abs hu₀.continuous hu₀s hrp_ge,
      psiZero_eq_zero_of_one_le_abs hu₀.continuous hu₀s hrm_ge,
      psiOne_eq_zero_of_one_le_abs hu₀.continuous hu₁.continuous hu₀s hu₁s μ hrp_ge,
      psiOne_eq_zero_of_one_le_abs hu₀.continuous hu₁.continuous hu₀s hu₁s μ hrm_ge]
    have hi0 := kernel_deriv_conv_case1 hlam0 hκ₁ hCK0 hM0 ht hr0 hB3 hK0_cd
      (fun y hy ↦ (hCK t y ht hy).2.2.1) (psiZero_contDiff hu₀).continuous
      (fun ρ ↦ (hM ρ).1) (fun ρ hρ ↦ psiZero_eq_zero_of_one_le_abs hu₀.continuous hu₀s hρ)
    have hi1 := kernel_deriv_conv_case1 hlam0 hκ₁ hCK0 hM0 ht hr0 hB3 hK1_cd
      (fun y hy ↦ (hCK t y ht hy).2.2.2) (psiOne_contDiff hu₀ hu₁ μ).continuous
      (fun ρ ↦ (hM ρ).2.2)
      (fun ρ hρ ↦ psiOne_eq_zero_of_one_le_abs hu₀.continuous hu₁.continuous hu₀s hu₁s μ hρ)
    simp only [one_div, mul_zero, add_zero, sub_zero, zero_add, one_mul]
    have htri := abs_add_le
      (c * ∫ ρ in (r - t + 1)..(r + t - 1), deriv (fun z ↦ epdK0 lam t z) (r - ρ) * ψ₀ ρ)
      (c * ∫ ρ in (r - t + 1)..(r + t - 1), deriv (fun z ↦ epdK1 lam t z) (r - ρ) * ψ₁ ρ)
    simp only [abs_mul, abs_of_pos hc0] at htri
    calc _ ≤ c * (6 * CK * M * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) +
          c * (6 * CK * M * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) := by
            linarith [mul_le_mul_of_nonneg_left hi0 hc0.le, mul_le_mul_of_nonneg_left hi1 hc0.le]
      _ = C₁ * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by dsimp only [C₁]; ring
      _ ≤ max C₁ C₂ * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
          gcongr; exact le_max_left _ _
  · have hA_le_3r : weightA t r ≤ 3 * (1 + r) := by
      rw [weightA_def]; rw [weightB_def] at hB3; linarith
    have h1_le_A : 1 ≤ 3 * (1 + r) * (weightA t r)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hA_pos]; exact hA_le_3r
    have h1_le_B : 1 ≤ (3 : ℝ) ^ (κ - 1) * weightB t r ^ (1 - κ) := by
      rw [show 1 - κ = -(κ - 1) by ring, Real.rpow_neg hB_pos.le, ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos hB_pos _)]
      exact Real.rpow_le_rpow hB_pos.le hB3.le (by linarith)
    have h1_AB : 1 ≤ 3 * (3 : ℝ) ^ (κ - 1) * ((1 + r) * (weightA t r)⁻¹ *
        weightB t r ^ (1 - κ)) := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (3 * (1 + r) * (weightA t r)⁻¹) * ((3 : ℝ) ^ (κ - 1) * weightB t r ^ (1 - κ)) :=
            mul_le_mul h1_le_A h1_le_B zero_le_one (by positivity)
        _ = _ := by ring
    have hQ1 : epdQ t 1 (t - 1) = 1 := by
      rw [epdQ_def, epdD_def, mul_one]; field_simp [(by linarith : t ≠ 0)]; ring
    have hQn : epdQ t 1 (1 - t) = 1 := by
      rw [show 1 - t = -(t - 1) by ring, epdQ_neg, hQ1]
    have hK_p := hCK t (t - 1) ht (by rw [abs_of_nonneg (by linarith)])
    have hK_n := hCK t (1 - t) ht (by rw [show 1 - t = -(t - 1) by ring, abs_neg,
      abs_of_nonneg (by linarith)])
    rw [hQ1, Real.one_rpow, mul_one] at hK_p; rw [hQn, Real.one_rpow, mul_one] at hK_n
    have hi0 := kernel_deriv_conv_case2 hlam0 hCK0 hM0 ht hr0 hrt hB3 hK0_cd
      (fun y hy ↦ (hCK t y ht hy).2.2.1) (psiZero_contDiff hu₀).continuous
      (fun ρ ↦ (hM ρ).1) (fun ρ hρ ↦ psiZero_eq_zero_of_one_le_abs hu₀.continuous hu₀s hρ)
    have hi1 := kernel_deriv_conv_case2 hlam0 hCK0 hM0 ht hr0 hrt hB3 hK1_cd
      (fun y hy ↦ (hCK t y ht hy).2.2.2) (psiOne_contDiff hu₀ hu₁ μ).continuous
      (fun ρ ↦ (hM ρ).2.2)
      (fun ρ hρ ↦ psiOne_eq_zero_of_one_le_abs hu₀.continuous hu₁.continuous hu₀s hu₁s μ hρ)
    have hterm : ∀ {K : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ},
        |K t (1 - t)| ≤ CK → |K t (t - 1)| ≤ CK → (∀ ρ, |ψ ρ| ≤ M) →
        |∫ ρ in (r - t + 1)..(r + t - 1), deriv (fun z ↦ K t z) (r - ρ) * ψ ρ| ≤
          2 * CK * (9 / 2 : ℝ) ^ lam * M * ((1 + r) * (weightA t r)⁻¹) →
        |1 * c * (K t (1 - t) * ψ (r + t - 1) - K t (t - 1) * ψ (r - t + 1) +
            ∫ ρ in (r - t + 1)..(r + t - 1), deriv (fun z ↦ K t z) (r - ρ) * ψ ρ)| ≤
          2 * c * CK * M + 2 * c * CK * (9 / 2 : ℝ) ^ lam * M * (3 : ℝ) ^ (κ - 1) *
            ((1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) := by
      intro K ψ hKn hKp hψ_bd hi
      have hbd_K : |K t (1 - t) * ψ (r + t - 1) - K t (t - 1) * ψ (r - t + 1)| ≤ 2 * CK * M := by
        have h1 : |K t (1 - t) * ψ (r + t - 1)| ≤ CK * M := by
          rw [abs_mul]; exact mul_le_mul hKn (hψ_bd _) (abs_nonneg _) hCK0.le
        have h2 : |K t (t - 1) * ψ (r - t + 1)| ≤ CK * M := by
          rw [abs_mul]; exact mul_le_mul hKp (hψ_bd _) (abs_nonneg _) hCK0.le
        linarith [abs_sub (K t (1 - t) * ψ (r + t - 1)) (K t (t - 1) * ψ (r - t + 1))]
      have hnn : 0 ≤ (1 + r) * (weightA t r)⁻¹ := by positivity
      have hi' : c * |∫ ρ in (r - t + 1)..(r + t - 1), deriv (fun z ↦ K t z) (r - ρ) * ψ ρ| ≤
          2 * c * CK * (9 / 2 : ℝ) ^ lam * M * (3 : ℝ) ^ (κ - 1) *
            ((1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) := by
        calc _ ≤ c * (2 * CK * (9 / 2 : ℝ) ^ lam * M * ((1 + r) * (weightA t r)⁻¹)) * 1 := by
                nlinarith [mul_le_mul_of_nonneg_left hi hc0.le]
          _ ≤ c * (2 * CK * (9 / 2 : ℝ) ^ lam * M * ((1 + r) * (weightA t r)⁻¹)) *
                ((3 : ℝ) ^ (κ - 1) * weightB t r ^ (1 - κ)) :=
              mul_le_mul_of_nonneg_left h1_le_B (by positivity)
          _ = _ := by ring
      rw [one_mul, abs_mul, abs_of_pos hc0]
      have htri_in := (abs_add_le (K t (1 - t) * ψ (r + t - 1) - K t (t - 1) * ψ (r - t + 1))
        (∫ ρ in (r - t + 1)..(r + t - 1), deriv (fun z ↦ K t z) (r - ρ) * ψ ρ)).trans
        (add_le_add hbd_K le_rfl)
      nlinarith
    have hb0 : |1 / 2 * (deriv ψ₀ (r + t - 1) + deriv ψ₀ (r - t + 1))| ≤ M := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [(abs_add_le (deriv ψ₀ (r + t - 1)) (deriv ψ₀ (r - t + 1))).trans
        (add_le_add (hM (r + t - 1)).2.1 (hM (r - t + 1)).2.1)]
    have hk0 := hterm hK_n.1 hK_p.1 (fun ρ ↦ (hM ρ).1) hi0
    have hk1 := hterm hK_n.2.1 hK_p.2.1 (fun ρ ↦ (hM ρ).2.2) hi1
    have htri := (abs_add_le
      (1 / 2 * (deriv ψ₀ (r + t - 1) + deriv ψ₀ (r - t + 1)) +
        1 * c * (epdK0 lam t (1 - t) * ψ₀ (r + t - 1) -
          epdK0 lam t (t - 1) * ψ₀ (r - t + 1) +
          ∫ ρ in (r - t + 1)..(r + t - 1), deriv (fun z ↦ epdK0 lam t z) (r - ρ) * ψ₀ ρ))
      (1 * c * (epdK1 lam t (1 - t) * ψ₁ (r + t - 1) -
        epdK1 lam t (t - 1) * ψ₁ (r - t + 1) +
        ∫ ρ in (r - t + 1)..(r + t - 1), deriv (fun z ↦ epdK1 lam t z) (r - ρ) * ψ₁ ρ))).trans
      (add_le_add (abs_add_le (1 / 2 * (deriv ψ₀ (r + t - 1) + deriv ψ₀ (r - t + 1)))
        (1 * c * (epdK0 lam t (1 - t) * ψ₀ (r + t - 1) -
          epdK0 lam t (t - 1) * ψ₀ (r - t + 1) +
          ∫ ρ in (r - t + 1)..(r + t - 1),
            deriv (fun z ↦ epdK0 lam t z) (r - ρ) * ψ₀ ρ))) le_rfl)
    have hconst : M + 4 * c * CK * M ≤ (3 * M + 12 * c * CK * M) * (3 : ℝ) ^ (κ - 1) *
        ((1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) := by
      calc M + 4 * c * CK * M = (M + 4 * c * CK * M) * 1 := by ring
        _ ≤ (M + 4 * c * CK * M) * (3 * (3 : ℝ) ^ (κ - 1) *
              ((1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ))) :=
            mul_le_mul_of_nonneg_left h1_AB (by positivity)
        _ = _ := by ring
    calc _ ≤ C₂ * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
          have : C₂ * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) =
              (3 * M + 12 * c * CK * M) * (3 : ℝ) ^ (κ - 1) *
                ((1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) +
              2 * c * CK * (9 / 2 : ℝ) ^ lam * M * (3 : ℝ) ^ (κ - 1) *
                ((1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) +
              2 * c * CK * (9 / 2 : ℝ) ^ lam * M * (3 : ℝ) ^ (κ - 1) *
                ((1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) := by
            dsimp only [C₂]; ring
          linarith
      _ ≤ max C₁ C₂ * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
          gcongr; exact le_max_right _ _

private lemma kernel_conv_case1 {K : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    {μ κ CK M t r : ℝ} (hlam0 : 0 < liouvilleLambda μ) (hκ₁ : κ < 2 - liouvilleLambda μ)
    (hCK0 : 0 < CK) (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hB3 : 3 ≤ weightB t r)
    (hK_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < p.1 ^ 2 + 1 })
    (hK_even : ∀ x : ℝ, K t (-x) = K t x)
    (hKd : ∀ y : ℝ, |y| ≤ t - 1 → |deriv (fun z ↦ K t z) y| ≤
      CK * epdQ t 1 y ^ liouvilleLambda μ * (|y| / epdD t 1 y))
    (hψ_cont : Continuous ψ) (hψ_odd : ∀ q : ℝ, ψ (-q) = -ψ q)
    (hψ_bd : ∀ ρ : ℝ, |ψ ρ| ≤ M) (hψ_van : ∀ ρ : ℝ, 1 ≤ |ρ| → ψ ρ = 0) :
    |∫ ρ in (r - t + 1)..(r + t - 1), K t (r - ρ) * ψ ρ| ≤
      6 * CK * M * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
  let lam := liouvilleLambda μ
  have hA_pos : 0 < weightA t r := weightA_pos ht hr0
  have htr2 : 2 ≤ t - r := by rw [weightB_def] at hB3; linarith
  have hB_ge1 : 1 ≤ weightB t r := by linarith
  have hB_pos : 0 < weightB t r := by linarith
  have hK_slice : ContDiffOn ℝ ∞ (K t) { z : ℝ | z ^ 2 < t ^ 2 + 1 } :=
    hK_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz ↦ ⟨by linarith, hz⟩
  have hK_cont_int : ContinuousOn (fun ρ ↦ K t (r - ρ) * ψ ρ)
      (Set.Icc (r - t + 1) (r + t - 1)) := by
    refine (hK_cd.continuousOn.comp (continuous_const.prodMk
      (continuous_const.sub continuous_id)).continuousOn fun ρ hρ ↦ ?_).mul
      hψ_cont.continuousOn
    have h1 : (r - ρ) ^ 2 ≤ (t - 1) ^ 2 := by
      have : |r - ρ| ≤ t - 1 := abs_le.mpr ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
      rw [← sq_abs (r - ρ)]; gcongr
    change 0 < t ∧ (r - ρ) ^ 2 < t ^ 2 + 1
    exact ⟨by linarith, by nlinarith⟩
  have hcut := integral_Icc_cut (by linarith : r - t + 1 ≤ -1) (by linarith : 1 ≤ r + t - 1)
    hK_cont_int (fun ρ hρ ↦ by simp [hψ_van ρ hρ])
  have hInt_all : IntervalIntegrable (fun ρ ↦ K t (r - ρ) * ψ ρ) volume (-1) 1 :=
    (hK_cont_int.mono (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸
      Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
  have hInt_L : IntervalIntegrable (fun ρ ↦ K t (r - ρ) * ψ ρ) volume (-1) 0 :=
    hInt_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (by norm_num)]; norm_num))
  have hInt_m : IntervalIntegrable (fun q ↦ K t (r - q) * ψ q) volume 0 1 :=
    hInt_all.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by norm_num)]; norm_num) Set.right_mem_uIcc)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt_L hInt_m
  have hleft : (∫ ρ in (-1 : ℝ)..0, K t (r - ρ) * ψ ρ) =
      -∫ q in (0 : ℝ)..1, K t (r + q) * ψ q := by
    have hc : (∫ ρ in (-1 : ℝ)..0, K t (r - ρ) * ψ ρ) =
        ∫ ρ in (-1 : ℝ)..0, (fun q ↦ K t (r + q) * ψ (-q)) (-ρ) :=
      intervalIntegral.integral_congr fun ρ _ ↦ by simp [sub_eq_add_neg]
    rw [hc, intervalIntegral.integral_comp_neg (f := fun q ↦ K t (r + q) * ψ (-q))]
    simp only [neg_zero, neg_neg, hψ_odd, mul_neg, intervalIntegral.integral_neg]
  have hInt_p : IntervalIntegrable (fun q ↦ K t (r + q) * ψ q) volume 0 1 := by
    have hcont_p : ContinuousOn (fun q ↦ K t (r + q) * ψ q) (Set.Icc 0 1) := by
      have hneg := (hK_cont_int.comp continuous_neg.continuousOn
        fun q (hq : q ∈ Set.Icc (0 : ℝ) 1) ↦ ⟨by linarith [hq.2], by linarith [hq.1]⟩).neg
      refine hneg.congr fun q _ ↦ ?_
      dsimp only [Pi.neg_apply, Function.comp_def]
      rw [sub_neg_eq_add, hψ_odd, mul_neg, neg_neg]
    rw [← Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hcont_p
    exact hcont_p.intervalIntegrable
  rw [hcut, ← hsplit, hleft, add_comm, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub hInt_m hInt_p]
  have hdiff_eq : (∫ q in (0 : ℝ)..1, (K t (r - q) * ψ q - K t (r + q) * ψ q)) =
      ∫ q in (0 : ℝ)..1, (K t (|r - q|) - K t (r + q)) * ψ q := by
    refine intervalIntegral.integral_congr fun q _ ↦ ?_
    have habs_K : K t (r - q) = K t (|r - q|) := by
      rcases le_or_gt 0 (r - q) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, hK_even]
    rw [habs_K]; ring
  rw [hdiff_eq]
  have hpt : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      |(K t (|r - q|) - K t (r + q)) * ψ q| ≤
        6 * CK * M * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
    intro q ⟨hq0, hq1⟩
    have hle_rq : |r - q| ≤ r + q := abs_le.mpr ⟨by linarith, by linarith⟩
    have hderiv_K : ∀ y ∈ Set.uIcc (|r - q|) (r + q), HasDerivAt (K t) (deriv (K t) y) y := by
      intro y hy; rw [Set.uIcc_of_le hle_rq] at hy
      have hy_nn : 0 ≤ y := (abs_nonneg (r - q)).trans hy.1
      have hy_t1 : y ≤ t - 1 := by linarith [hy.2]
      have hy_sq : y ^ 2 < t ^ 2 + 1 := by
        have h1 : y ^ 2 ≤ (t - 1) ^ 2 := by nlinarith
        have h2 : (t - 1) ^ 2 < t ^ 2 + 1 := by nlinarith
        linarith
      exact ((hK_slice.differentiableOn (by simp) y hy_sq).differentiableAt
        ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hy_sq)).hasDerivAt
    have hcont_dK : IntervalIntegrable (fun y ↦ deriv (K t) y) volume (|r - q|) (r + q) := by
      have hcd := (hK_slice.deriv_of_isOpen (isOpen_lt (continuous_pow 2) continuous_const)
        (m := ∞) (by simp)).continuousOn.mono fun y (hy : y ∈ Set.Icc (|r - q|) (r + q)) ↦ by
          have : 0 ≤ y := (abs_nonneg _).trans hy.1
          have : y ≤ t - 1 := by linarith [hy.2]
          have h1 : y ^ 2 ≤ (t - 1) ^ 2 := by nlinarith
          have h2 : (t - 1) ^ 2 < t ^ 2 + 1 := by nlinarith
          change y ^ 2 < t ^ 2 + 1
          linarith
      exact (Set.uIcc_of_le hle_rq ▸ hcd).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_K hcont_dK
    have hy_bd : ∀ y ∈ Set.Icc (|r - q|) (r + q),
        |deriv (K t) y| ≤ 3 * CK * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) * y := by
      intro y hy
      have hy_nn : 0 ≤ y := (abs_nonneg _).trans hy.1
      have hy_t1 : |y| ≤ t - 1 := by rw [abs_of_nonneg hy_nn]; linarith [hy.2]
      have hy_hi : |y| ≤ r + 1 := by rw [abs_of_nonneg hy_nn]; linarith [hy.2]
      have hy_sub : t + 1 - |y| ≤ weightB t r + 1 := by
        have : r - q ≤ |r - q| := le_abs_self _
        rw [abs_of_nonneg hy_nn, weightB_def]; linarith [hy.1]
      have hDQ := epdD_case1_bounds ht hr0 hB3 hy_hi hy_sub
      have hQ_ge : 1 ≤ epdQ t 1 y := epdQ_ge_one (by linarith) one_pos
        (by rw [abs_of_nonneg (by linarith : 0 ≤ t - 1)]; exact hy_t1)
      have hQ_pos : 0 < epdQ t 1 y := by linarith
      have hD_pos : 0 < epdD t 1 y := lt_of_lt_of_le (by positivity) hDQ.1
      have hQ_rpow : epdQ t 1 y ^ lam ≤ weightB t r ^ lam :=
        Real.rpow_le_rpow hQ_pos.le hDQ.2 hlam0.le
      have hdiv : |y| / epdD t 1 y ≤ y / (1 / 3 * weightA t r * weightB t r) := by
        rw [abs_of_nonneg hy_nn]; exact div_le_div₀ hy_nn le_rfl (by positivity) hDQ.1
      have hdiv_nn : 0 ≤ |y| / epdD t 1 y := div_nonneg (abs_nonneg _) hD_pos.le
      have hB_exp : weightB t r ^ (lam - 1) ≤ weightB t r ^ (1 - κ) :=
        Real.rpow_le_rpow_of_exponent_le hB_ge1 (by dsimp only [lam]; linarith)
      calc |deriv (K t) y| ≤ CK * epdQ t 1 y ^ lam * (|y| / epdD t 1 y) := hKd y hy_t1
        _ ≤ CK * weightB t r ^ lam * (y / (1 / 3 * weightA t r * weightB t r)) := by gcongr
        _ = 3 * CK * (weightA t r)⁻¹ * (weightB t r ^ lam * (weightB t r)⁻¹) * y := by
            field_simp [hA_pos.ne', hB_pos.ne']
        _ = 3 * CK * (weightA t r)⁻¹ * weightB t r ^ (lam - 1) * y := by
            rw [← Real.rpow_neg_one (weightB t r), ← Real.rpow_add hB_pos, sub_eq_add_neg]
        _ ≤ 3 * CK * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) * y := by gcongr
    have h_id : (∫ y in (|r - q|)..(r + q), y) = ((r + q) ^ 2 - |r - q| ^ 2) / 2 := by
      have hd : ∀ y ∈ Set.uIcc (|r - q|) (r + q), HasDerivAt (fun x : ℝ ↦ x * x / 2) y y :=
        fun y _ ↦ by simpa [two_mul] using ((hasDerivAt_id y).mul (hasDerivAt_id y)).div_const 2
      have hftc_id := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        continuousOn_id.intervalIntegrable
      rw [hftc_id]; ring
    have hlin_int : (∫ y in (|r - q|)..(r + q),
        3 * CK * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) * y) =
        3 * CK * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) * (2 * r * q) := by
      rw [intervalIntegral.integral_const_mul, h_id, sq_abs]; ring
    have hK_diff_bd : |K t (|r - q|) - K t (r + q)| ≤
        6 * CK * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
      rw [← neg_sub (K t (r + q)), abs_neg, ← hftc]
      have hnorm : |∫ y in (|r - q|)..(r + q), deriv (K t) y| ≤
          ∫ y in (|r - q|)..(r + q), |deriv (K t) y| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := fun y ↦ deriv (K t) y) hle_rq
      calc |∫ y in (|r - q|)..(r + q), deriv (K t) y|
          ≤ ∫ y in (|r - q|)..(r + q), |deriv (K t) y| := hnorm
        _ ≤ ∫ y in (|r - q|)..(r + q),
              3 * CK * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) * y :=
            intervalIntegral.integral_mono_on hle_rq hcont_dK.abs
              (continuous_const.mul continuous_id).continuousOn.intervalIntegrable hy_bd
        _ = 6 * CK * r * q * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by rw [hlin_int]; ring
        _ ≤ 6 * CK * r * 1 * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by gcongr
        _ = 6 * CK * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by ring
    rw [abs_mul]
    calc |K t (|r - q|) - K t (r + q)| * |ψ q|
        ≤ (6 * CK * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) * M :=
          mul_le_mul hK_diff_bd (hψ_bd q) (abs_nonneg _) (by positivity)
      _ = 6 * CK * M * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by ring
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun q ↦ (K t (|r - q|) - K t (r + q)) * ψ q) (a := (0 : ℝ)) (b := 1)
    (C := 6 * CK * M * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ))
    fun q hq ↦ by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hq
      exact hpt q ⟨hq.1.le, hq.2⟩

private lemma kernel_conv_case2 {K : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    {lam CK M t r : ℝ} (hlam0 : 0 < lam) (hCK0 : 0 < CK) (hM0 : 0 < M)
    (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hrt : r ≤ t) (hB3 : weightB t r < 3)
    (hK_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < p.1 ^ 2 + 1 })
    (hKd : ∀ y : ℝ, |y| ≤ t - 1 → |K t y| ≤ CK * epdQ t 1 y ^ lam)
    (hψ_cont : Continuous ψ) (hψ_bd : ∀ ρ : ℝ, |ψ ρ| ≤ M)
    (hψ_van : ∀ ρ : ℝ, 1 ≤ |ρ| → ψ ρ = 0) :
    |∫ ρ in (r - t + 1)..(r + t - 1), K t (r - ρ) * ψ ρ| ≤
      2 * CK * (9 / 2 : ℝ) ^ lam * M := by
  have hcont : ContinuousOn (fun ρ ↦ K t (r - ρ) * ψ ρ) (Set.Icc (r - t + 1) (r + t - 1)) := by
    refine (hK_cd.continuousOn.comp (continuous_const.prodMk
      (continuous_const.sub continuous_id)).continuousOn fun ρ hρ ↦ ?_).mul
      hψ_cont.continuousOn
    have h1 : (r - ρ) ^ 2 ≤ (t - 1) ^ 2 := by
      have : |r - ρ| ≤ t - 1 := abs_le.mpr ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
      rw [← sq_abs (r - ρ)]; gcongr
    change 0 < t ∧ (r - ρ) ^ 2 < t ^ 2 + 1
    exact ⟨by linarith, by nlinarith⟩
  refine (integral_abs_le_of_vanish (by linarith) hcont (C₀ := CK * (9 / 2 : ℝ) ^ lam * M)
    (by positivity) (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ by simp [hψ_van ρ hρ])).trans_eq (by ring)
  have hDQ := epdD_case2_bounds ht hr0 hrt hB3 hρ.1.1 hρ.1.2 (abs_le.mpr hρ.2)
  have hy_t1 : |r - ρ| ≤ t - 1 := abs_le.mpr ⟨by linarith [hρ.1.2], by linarith [hρ.1.1]⟩
  have hQ_pos : 0 < epdQ t 1 (r - ρ) := by linarith [hDQ.2.2.1]
  have hQ_rpow : epdQ t 1 (r - ρ) ^ lam ≤ (9 / 2 : ℝ) ^ lam :=
    Real.rpow_le_rpow hQ_pos.le hDQ.2.2.2 hlam0.le
  rw [abs_mul]
  calc |K t (r - ρ)| * |ψ ρ|
      ≤ (CK * epdQ t 1 (r - ρ) ^ lam) * M :=
        mul_le_mul (hKd (r - ρ) hy_t1) (hψ_bd ρ) (abs_nonneg _)
          (mul_nonneg hCK0.le (Real.rpow_nonneg hQ_pos.le _))
    _ ≤ CK * (9 / 2 : ℝ) ^ lam * M := by gcongr

private lemma psiLin_bound_unit {μ κ : ℝ} {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hμ₀ : 2 < μ) (hμ₁ : μ < 3) (hκ₀ : 1 < κ) (hκ₁ : κ < 2 - liouvilleLambda μ)
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (hu₀s : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hu₁s : tsupport u₁ ⊆ Metric.closedBall 0 1) :
    ∃ C > 0, ∀ t r : ℝ, 1 ≤ t → 0 ≤ r → r ≤ t →
      |psiLin μ u₀ u₁ 1 t r| ≤ C * r * (weightA t r)⁻¹ * (weightB t r) ^ (1 - κ) := by
  let lam := liouvilleLambda μ
  have hlam0 : 0 < lam := by dsimp only [lam]; rw [liouvilleLambda_def]; linarith
  have hlam1 : lam < 1 / 2 := by dsimp only [lam]; rw [liouvilleLambda_def]; linarith
  obtain ⟨CK, hCK0, hCK⟩ := epdK0_epdK1_bounds hlam0 hlam1
  obtain ⟨M, hM0, hM⟩ := initial_data_bounds hu₀ hu₁ hu₀s hu₁s μ
  obtain ⟨Cd, hCd0, hCd⟩ := psiLin_deriv_bound_unit hμ₀ hμ₁ hκ₀ hκ₁ hu₀ hu₁ hu₀s hu₁s
  obtain ⟨hK1_cd, hK0_cd⟩ := epdK_contDiffOn lam
  let c := epdConst lam
  have hc0 : 0 < c := epdConst_pos lam
  let ψ₀ := psiZero u₀
  let ψ₁ := psiOne u₀ u₁ μ
  let C₁ : ℝ := 12 * c * CK * M
  let C₂ : ℝ := 5 * (3 : ℝ) ^ (κ - 1) * (M + 4 * c * CK * (9 / 2 : ℝ) ^ lam * M + Cd)
  refine ⟨max C₁ C₂, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t r ht hr0 hrt ↦ ?_⟩
  have hA_pos : 0 < weightA t r := weightA_pos ht hr0
  have hB_pos : 0 < weightB t r := by linarith [one_le_weightB hrt]
  rcases le_or_gt 3 (weightB t r) with hB3 | hB3
  · have htr2 : 2 ≤ t - r := by rw [weightB_def] at hB3; linarith
    have hrp_ge : 1 ≤ |r + t - 1| := le_abs.mpr (Or.inl (by linarith))
    have hrm_ge : 1 ≤ |r - t + 1| := le_abs.mpr (Or.inr (by linarith))
    have hi0 := kernel_conv_case1 hlam0 hκ₁ hCK0 ht hr0 hB3 hK0_cd (epdK0_neg lam t)
      (fun y hy ↦ (hCK t y ht hy).2.2.1) (psiZero_contDiff hu₀).continuous
      (psiZero_neg_of_isRadial hu₀r) (fun ρ ↦ (hM ρ).1)
      (fun ρ hρ ↦ psiZero_eq_zero_of_one_le_abs hu₀.continuous hu₀s hρ)
    have hi1 := kernel_conv_case1 hlam0 hκ₁ hCK0 ht hr0 hB3 hK1_cd (epdK1_neg lam t)
      (fun y hy ↦ (hCK t y ht hy).2.2.2) (psiOne_contDiff hu₀ hu₁ μ).continuous
      (psiOne_neg_of_isRadial hu₀r hu₁r μ) (fun ρ ↦ (hM ρ).2.2)
      (fun ρ hρ ↦ psiOne_eq_zero_of_one_le_abs hu₀.continuous hu₁.continuous hu₀s hu₁s μ hρ)
    rw [psiLin_def, psiZero_eq_zero_of_one_le_abs hu₀.continuous hu₀s hrp_ge,
      psiZero_eq_zero_of_one_le_abs hu₀.continuous hu₀s hrm_ge]
    simp only [add_zero, mul_zero, zero_add, one_mul]
    have htri := abs_add_le
      (c * ∫ ρ in (r - t + 1)..(r + t - 1), epdK0 lam t (r - ρ) * ψ₀ ρ)
      (c * ∫ ρ in (r - t + 1)..(r + t - 1), epdK1 lam t (r - ρ) * ψ₁ ρ)
    simp only [abs_mul, abs_of_pos hc0] at htri
    calc _ ≤ c * (6 * CK * M * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) +
          c * (6 * CK * M * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) := by
            linarith [mul_le_mul_of_nonneg_left hi0 hc0.le, mul_le_mul_of_nonneg_left hi1 hc0.le]
      _ = C₁ * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by dsimp only [C₁]; ring
      _ ≤ max C₁ C₂ * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
          gcongr; exact le_max_left _ _
  · have h1_le_B : 1 ≤ (3 : ℝ) ^ (κ - 1) * weightB t r ^ (1 - κ) := by
      rw [show 1 - κ = -(κ - 1) by ring, Real.rpow_neg hB_pos.le, ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos hB_pos _)]
      exact Real.rpow_le_rpow hB_pos.le hB3.le (by linarith)
    rcases le_or_gt 1 r with hr1 | hr1
    · have hA_le_5r : weightA t r ≤ 5 * r := by
        rw [weightA_def]; rw [weightB_def] at hB3; linarith
      have h1_AB : 1 ≤ 5 * (3 : ℝ) ^ (κ - 1) * (r * (weightA t r)⁻¹ *
          weightB t r ^ (1 - κ)) := by
        have h1A : 1 ≤ 5 * r * (weightA t r)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hA_pos]; exact hA_le_5r
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ (5 * r * (weightA t r)⁻¹) * ((3 : ℝ) ^ (κ - 1) * weightB t r ^ (1 - κ)) :=
              mul_le_mul h1A h1_le_B zero_le_one (by positivity)
          _ = _ := by ring
      have hi0 := kernel_conv_case2 hlam0 hCK0 hM0 ht hr0 hrt hB3 hK0_cd
        (fun y hy ↦ (hCK t y ht hy).1) (psiZero_contDiff hu₀).continuous
        (fun ρ ↦ (hM ρ).1) (fun ρ hρ ↦ psiZero_eq_zero_of_one_le_abs hu₀.continuous hu₀s hρ)
      have hi1 := kernel_conv_case2 hlam0 hCK0 hM0 ht hr0 hrt hB3 hK1_cd
        (fun y hy ↦ (hCK t y ht hy).2.1) (psiOne_contDiff hu₀ hu₁ μ).continuous
        (fun ρ ↦ (hM ρ).2.2)
        (fun ρ hρ ↦ psiOne_eq_zero_of_one_le_abs hu₀.continuous hu₁.continuous hu₀s hu₁s μ hρ)
      rw [psiLin_def]
      have hb0 : |1 / 2 * (ψ₀ (r + t - 1) + ψ₀ (r - t + 1))| ≤ M := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [(abs_add_le (ψ₀ (r + t - 1)) (ψ₀ (r - t + 1))).trans
          (add_le_add (hM (r + t - 1)).1 (hM (r - t + 1)).1)]
      have hmul : ∀ {I : ℝ}, |I| ≤ 2 * CK * (9 / 2 : ℝ) ^ lam * M →
          |1 * c * I| ≤ 2 * c * CK * (9 / 2 : ℝ) ^ lam * M := fun {I} hI ↦ by
        rw [one_mul, abs_mul, abs_of_pos hc0]
        calc c * |I| ≤ c * (2 * CK * (9 / 2 : ℝ) ^ lam * M) := mul_le_mul_of_nonneg_left hI hc0.le
          _ = _ := by ring
      have htri := (abs_add_le
        (1 / 2 * (ψ₀ (r + t - 1) + ψ₀ (r - t + 1)) +
          1 * c * ∫ ρ in (r - t + 1)..(r + t - 1), epdK0 lam t (r - ρ) * ψ₀ ρ)
        (1 * c * ∫ ρ in (r - t + 1)..(r + t - 1), epdK1 lam t (r - ρ) * ψ₁ ρ)).trans
        (add_le_add (abs_add_le (1 / 2 * (ψ₀ (r + t - 1) + ψ₀ (r - t + 1)))
          (1 * c * ∫ ρ in (r - t + 1)..(r + t - 1), epdK0 lam t (r - ρ) * ψ₀ ρ)) le_rfl)
      have hraw : |(1 / 2 * (ψ₀ (r + t - 1) + ψ₀ (r - t + 1)) +
          1 * c * (∫ ρ in (r - t + 1)..(r + t - 1), epdK0 lam t (r - ρ) * ψ₀ ρ)) +
          1 * c * (∫ ρ in (r - t + 1)..(r + t - 1), epdK1 lam t (r - ρ) * ψ₁ ρ)| ≤
          M + 4 * c * CK * (9 / 2 : ℝ) ^ lam * M := by
        linarith [htri, hmul hi0, hmul hi1]
      dsimp only [ψ₀, ψ₁, c] at hraw
      calc _ ≤ (M + 4 * c * CK * (9 / 2 : ℝ) ^ lam * M) * 1 := by linarith
        _ ≤ (M + 4 * c * CK * (9 / 2 : ℝ) ^ lam * M) *
              (5 * (3 : ℝ) ^ (κ - 1) * (r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ))) :=
            mul_le_mul_of_nonneg_left h1_AB (by positivity)
        _ ≤ C₂ * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
            have hnn : 0 ≤ Cd * (5 * (3 : ℝ) ^ (κ - 1) *
                (r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ))) := by positivity
            dsimp only [C₂]; linarith
        _ ≤ max C₁ C₂ * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
            gcongr; exact le_max_right _ _
    · have hA_lt5 : weightA t r ≤ 5 := by rw [weightA_def]; rw [weightB_def] at hB3; linarith
      have h1_AB : 1 ≤ 5 * (3 : ℝ) ^ (κ - 1) * ((weightA t r)⁻¹ * weightB t r ^ (1 - κ)) := by
        have h1A : 1 ≤ 5 * (weightA t r)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hA_pos]; exact hA_lt5
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ (5 * (weightA t r)⁻¹) * ((3 : ℝ) ^ (κ - 1) * weightB t r ^ (1 - κ)) :=
              mul_le_mul h1A h1_le_B zero_le_one (by positivity)
          _ = _ := by ring
      have hslice : ContDiff ℝ ∞ (fun y ↦ psiLin μ u₀ u₁ 1 t y) := by
        rw [← contDiffOn_univ]
        exact (psiLin_contDiffOn μ hu₀ hu₁ 1).comp
          (contDiff_const.prodMk contDiff_id).contDiffOn (s := Set.univ) fun y _ ↦ ⟨ht, trivial⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ (hslice.differentiable (by simp) y).hasDerivAt)
        ((hslice.continuous_deriv (by simp)).intervalIntegrable 0 r)
      rw [psiLin_zero hu₀r hu₁r, sub_zero] at hftc
      have hpt : ∀ q ∈ Set.uIoc (0 : ℝ) r,
          ‖deriv (fun y ↦ psiLin μ u₀ u₁ 1 t y) q‖ ≤ Cd := by
        intro q hq; rw [Set.uIoc_of_le hr0] at hq
        have hq0 : 0 ≤ q := hq.1.le; have hqt : q ≤ t := hq.2.trans hrt
        have hBq_ge1 : 1 ≤ weightB t q := one_le_weightB hqt
        have hBq0 : 0 ≤ weightB t q := by linarith
        have h1q_A : (1 + q) * (weightA t q)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (weightA_pos ht hq0), weightA_def]; linarith
        have hBq_le1 : weightB t q ^ (1 - κ) ≤ 1 := by
          rw [show 1 - κ = -(κ - 1) by ring, Real.rpow_neg hBq0]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hBq_ge1 (by linarith))
        have hBq_pow0 : 0 ≤ weightB t q ^ (1 - κ) := Real.rpow_nonneg hBq0 _
        rw [Real.norm_eq_abs]
        calc |deriv (fun y ↦ psiLin μ u₀ u₁ 1 t y) q|
            ≤ Cd * ((1 + q) * (weightA t q)⁻¹) * weightB t q ^ (1 - κ) := by
              linarith [hCd t q ht hq0 hqt]
          _ ≤ Cd * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h1q_A hCd0.le) hBq_le1
              hBq_pow0 (by positivity)
          _ = Cd := by ring
      have hbd_Cd : |psiLin μ u₀ u₁ 1 t r| ≤ Cd * r := by
        rw [← hftc]
        simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      calc |psiLin μ u₀ u₁ 1 t r| ≤ Cd * r := hbd_Cd
        _ = Cd * r * 1 := by ring
        _ ≤ Cd * r * (5 * (3 : ℝ) ^ (κ - 1) * ((weightA t r)⁻¹ * weightB t r ^ (1 - κ))) :=
            mul_le_mul_of_nonneg_left h1_AB (by positivity)
        _ ≤ C₂ * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
            have hnn : 0 ≤ 5 * (3 : ℝ) ^ (κ - 1) * (M + 4 * c * CK * (9 / 2 : ℝ) ^ lam * M) *
                r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by positivity
            dsimp only [C₂]; linarith
        _ ≤ max C₁ C₂ * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
            gcongr; exact le_max_right _ _

/-- Weighted linear estimate for unit amplitude `ε = 1` on `1 ≤ t`, `0 ≤ r ≤ t`. -/
theorem wLin_unit_weighted_bound {μ κ : ℝ} {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hμ₀ : 2 < μ) (hμ₁ : μ < 3) (hκ₀ : 1 < κ) (hκ₁ : κ < 2 - liouvilleLambda μ)
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (hu₀s : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hu₁s : tsupport u₁ ⊆ Metric.closedBall 0 1) :
    ∃ C > 0, ∀ t r : ℝ, 1 ≤ t → 0 ≤ r → r ≤ t →
      |wLin μ u₀ u₁ 1 t r| + (1 + r)⁻¹ * |deriv (fun y ↦ y * wLin μ u₀ u₁ 1 t y) r| ≤
        C * (weightA t r)⁻¹ * (weightB t r) ^ (1 - κ) := by
  obtain ⟨Cp, hCp0, hCp⟩ := psiLin_bound_unit hμ₀ hμ₁ hκ₀ hκ₁ hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s
  obtain ⟨Cd, hCd0, hCd⟩ := psiLin_deriv_bound_unit hμ₀ hμ₁ hκ₀ hκ₁ hu₀ hu₁ hu₀s hu₁s
  refine ⟨2 * max Cp Cd, by positivity, fun t r ht hr0 hrt ↦ ?_⟩
  have h1r : 0 < 1 + r := by linarith
  have hB_nn : 0 ≤ weightB t r ^ (1 - κ) :=
    Real.rpow_nonneg (by linarith [one_le_weightB hrt]) _
  have hA_nn : 0 ≤ (weightA t r)⁻¹ := inv_nonneg.mpr (weightA_pos ht hr0).le
  have hderiv_bd : (1 + r)⁻¹ * |deriv (fun y ↦ y * wLin μ u₀ u₁ 1 t y) r| ≤
      max Cp Cd * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
    rw [deriv_mul_wLin hu₀r hu₁r]
    calc (1 + r)⁻¹ * |deriv (fun y ↦ psiLin μ u₀ u₁ 1 t y) r|
        ≤ (1 + r)⁻¹ * (Cd * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) :=
          mul_le_mul_of_nonneg_left (hCd t r ht hr0 hrt) (by positivity)
      _ = Cd * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by field_simp [h1r.ne']
      _ ≤ max Cp Cd * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by gcongr; exact le_max_right _ _
  have hw_bd : |wLin μ u₀ u₁ 1 t r| ≤ max Cp Cd * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · rw [wLin_def]; simp only [ite_true]
      calc |deriv (fun y ↦ psiLin μ u₀ u₁ 1 t y) 0|
          ≤ Cd * (1 + 0) * (weightA t 0)⁻¹ * weightB t 0 ^ (1 - κ) := hCd t 0 ht le_rfl hrt
        _ = Cd * (weightA t 0)⁻¹ * weightB t 0 ^ (1 - κ) := by ring
        _ ≤ max Cp Cd * (weightA t 0)⁻¹ * weightB t 0 ^ (1 - κ) := by gcongr; exact le_max_right _ _
    · rw [wLin_of_ne_zero μ u₀ u₁ 1 t hr_pos.ne', abs_div, abs_of_pos hr_pos]
      calc |psiLin μ u₀ u₁ 1 t r| / r
          ≤ (Cp * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) / r :=
            div_le_div_of_nonneg_right (hCp t r ht hr0 hrt) hr_pos.le
        _ = Cp * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by field_simp [hr_pos.ne']
        _ ≤ max Cp Cd * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by gcongr; exact le_max_left _ _
  calc _ ≤ 2 * max Cp Cd * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by linarith

/-- Pointwise `X_κ` integrand bound for `w_lin` given a unit-amplitude estimate. -/
theorem weightedVal_wLin_le {μ κ C ε t r : ℝ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (hC : ∀ t r : ℝ, 1 ≤ t → 0 ≤ r → r ≤ t →
      |wLin μ u₀ u₁ 1 t r| + (1 + r)⁻¹ * |deriv (fun y ↦ y * wLin μ u₀ u₁ 1 t y) r| ≤
        C * (weightA t r)⁻¹ * weightB t r ^ (1 - κ))
    (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    weightedVal κ (fun p : ℝ × ℝ ↦ if 1 ≤ p.1 then wLin μ u₀ u₁ ε p.1 p.2 else 0) t r ≤
      C * |ε| := by
  let f : ℝ × ℝ → ℝ := fun p ↦ if 1 ≤ p.1 then wLin μ u₀ u₁ ε p.1 p.2 else 0
  have hf_eq : f (t, r) = ε * wLin μ u₀ u₁ 1 t r := by
    dsimp only [f]; simp [ht, wLin_smul hu₀ hu₁ μ ε ht r]
  have hderiv_eq : deriv (fun y ↦ y * f (t, y)) r =
      ε * deriv (fun y ↦ y * wLin μ u₀ u₁ 1 t y) r := by
    have heq : (fun y ↦ y * f (t, y)) = fun y ↦ ε * (y * wLin μ u₀ u₁ 1 t y) := by
      funext y
      have hy : f (t, y) = wLin μ u₀ u₁ ε t y := by dsimp only [f]; simp [ht]
      rw [hy, mul_wLin_eq_psiLin hu₀r hu₁r, psiLin_smul, ← mul_wLin_eq_psiLin hu₀r hu₁r]
    rw [heq, deriv_const_mul _ (wLin_differentiable_mul μ hu₀ hu₁ hu₀r hu₁r 1 ht r)]
  have hA_pos : 0 < weightA t r := weightA_pos ht hr0
  have hB_pos : 0 < weightB t r := by linarith [one_le_weightB hrt]
  have hB_inv : weightB t r ^ (κ - 1) * weightB t r ^ (1 - κ) = 1 := by
    rw [← Real.rpow_add hB_pos, show (κ - 1) + (1 - κ) = 0 by ring, Real.rpow_zero]
  change weightedVal κ f t r ≤ C * |ε|
  rw [weightedVal_def, hf_eq, hderiv_eq, abs_mul, abs_mul]
  calc weightA t r * weightB t r ^ (κ - 1) * (|ε| * |wLin μ u₀ u₁ 1 t r|) +
        weightA t r * weightB t r ^ (κ - 1) / (1 + r) *
          (|ε| * |deriv (fun y ↦ y * wLin μ u₀ u₁ 1 t y) r|)
      = |ε| * (weightA t r * weightB t r ^ (κ - 1)) *
          (|wLin μ u₀ u₁ 1 t r| +
            (1 + r)⁻¹ * |deriv (fun y ↦ y * wLin μ u₀ u₁ 1 t y) r|) := by
          rw [div_eq_mul_inv]; ring
    _ ≤ |ε| * (weightA t r * weightB t r ^ (κ - 1)) *
          (C * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) :=
          mul_le_mul_of_nonneg_left (hC t r ht hr0 hrt) (by positivity)
    _ = C * |ε| * ((weightA t r * (weightA t r)⁻¹) *
          (weightB t r ^ (κ - 1) * weightB t r ^ (1 - κ))) := by ring
    _ = C * |ε| := by rw [mul_inv_cancel₀ hA_pos.ne', hB_inv, mul_one, mul_one]

/-- Embedding of the homogeneous radial solution `w_lin` into `WeightedRadialSpace κ` (`X_κ`). -/
def wLinSpace (μ : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ) {κ : ℝ}
    (hμ₀ : 2 < μ) (hμ₁ : μ < 3) (hκ₀ : 1 < κ) (hκ₁ : κ < 2 - liouvilleLambda μ)
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (hu₀s : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hu₁s : tsupport u₁ ⊆ Metric.closedBall 0 1) : WeightedRadialSpace κ :=
  let f : ℝ × ℝ → ℝ := fun p ↦ if 1 ≤ p.1 then wLin μ u₀ u₁ ε p.1 p.2 else 0
  let C : ℝ := Classical.choose
    (wLin_unit_weighted_bound hμ₀ hμ₁ hκ₀ hκ₁ hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s)
  have hC := Classical.choose_spec
    (wLin_unit_weighted_bound hμ₀ hμ₁ hκ₀ hκ₁ hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s)
  WeightedRadialSpace.mkOfBounds f
    (fun {t r} ht ↦ by dsimp only [f]; simp [not_le.mpr ht])
    ((wLin_continuousOn μ hu₀ hu₁ hu₀r hu₁r ε).congr fun p hp ↦ by
      dsimp only [f]; simp [Set.mem_Ici.mp hp.1])
    (fun {t} ht r ↦ by dsimp only [f]; simp [ht, wLin_even hu₀r hu₁r])
    (fun {t} ht ↦ by
      have heq : (fun r ↦ r * f (t, r)) = fun r ↦ r * wLin μ u₀ u₁ ε t r :=
        funext fun r ↦ by dsimp only [f]; simp [ht]
      rw [heq]; exact wLin_differentiable_mul μ hu₀ hu₁ hu₀r hu₁r ε ht)
    ((wLin_contDiffOn_deriv_mul μ hu₀ hu₁ hu₀r hu₁r ε).continuousOn.congr fun p hp ↦ by
      have heq : (fun y ↦ y * f (p.1, y)) = fun y ↦ y * wLin μ u₀ u₁ ε p.1 y :=
        funext fun y ↦ by dsimp only [f]; simp [Set.mem_Ici.mp hp.1]
      dsimp only; rw [heq])
    (fun {t r} ht hr ↦ by
      dsimp only [f]
      simp [ht, wLin_eq_zero_of_cone μ hu₀.continuous hu₁.continuous hu₀s hu₁s ε ht hr])
    (C * |ε|)
    (fun {t r} ht hr0 hrt ↦ weightedVal_wLin_le hu₀ hu₁ hu₀r hu₁r hC.2 ht hr0 hrt)

/-- Pointwise evaluation formula for `wLinSpace`. -/
@[simp]
theorem wLinSpace_apply (μ : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ) {κ : ℝ}
    (hμ₀ : 2 < μ) (hμ₁ : μ < 3) (hκ₀ : 1 < κ) (hκ₁ : κ < 2 - liouvilleLambda μ)
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (hu₀s : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hu₁s : tsupport u₁ ⊆ Metric.closedBall 0 1) (t r : ℝ) :
    wLinSpace μ u₀ u₁ ε hμ₀ hμ₁ hκ₀ hκ₁ hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s (t, r) =
      if 1 ≤ t then wLin μ u₀ u₁ ε t r else 0 := by rfl

/-- **Proposition `prop:linear` (`\eqref{eq:linear-weighted}` & `\eqref{QQ-29}`)**:
for `2 < μ < 3`, `1 < κ < 2 - λ`, and smooth radial compactly supported initial data `(u_0, u_1)`,
`w_lin` satisfies the weighted spacetime estimate `\eqref{eq:linear-weighted}` and belongs to
`X_κ` with norm `‖w_lin‖_{X_κ} ≤ C |ε|`. -/
theorem linear_weighted_estimate {μ κ : ℝ} {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hμ₀ : 2 < μ) (hμ₁ : μ < 3) (hκ₀ : 1 < κ) (hκ₁ : κ < 2 - liouvilleLambda μ)
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (hu₀s : tsupport u₀ ⊆ Metric.closedBall 0 1)
    (hu₁s : tsupport u₁ ⊆ Metric.closedBall 0 1) :
    ∃ C > 0,
      (∀ ε ≥ 0, ∀ t r : ℝ, 1 ≤ t → 0 ≤ r → r ≤ t →
        |wLin μ u₀ u₁ ε t r| + (1 + r)⁻¹ * |deriv (fun y ↦ y * wLin μ u₀ u₁ ε t y) r| ≤
          C * ε * (weightA t r)⁻¹ * (weightB t r) ^ (1 - κ)) ∧
      (∀ ε : ℝ,
        ‖wLinSpace μ u₀ u₁ ε hμ₀ hμ₁ hκ₀ hκ₁ hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s‖ ≤ C * |ε|) := by
  let C : ℝ := Classical.choose
    (wLin_unit_weighted_bound hμ₀ hμ₁ hκ₀ hκ₁ hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s)
  have hC := Classical.choose_spec
    (wLin_unit_weighted_bound hμ₀ hμ₁ hκ₀ hκ₁ hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s)
  refine ⟨C, hC.1, fun ε hε t r ht hr0 hrt ↦ ?_, fun ε ↦ ?_⟩
  · rw [wLin_smul hu₀ hu₁ μ ε ht r, deriv_mul_wLin_smul hu₀ hu₁ hu₀r hu₁r μ ε ht r,
      abs_mul, abs_mul, abs_of_nonneg hε]
    calc ε * |wLin μ u₀ u₁ 1 t r| + (1 + r)⁻¹ * (ε * |deriv (fun y ↦ y * wLin μ u₀ u₁ 1 t y) r|)
        = ε * (|wLin μ u₀ u₁ 1 t r| + (1 + r)⁻¹ * |deriv (fun y ↦ y * wLin μ u₀ u₁ 1 t y) r|) :=
          by ring
      _ ≤ ε * (C * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) :=
          mul_le_mul_of_nonneg_left (hC.2 t r ht hr0 hrt) hε
      _ = C * ε * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by ring
  · refine WeightedRadialSpace.norm_le_of_forall_weightedVal_le _ fun t r ht hr0 hrt ↦ ?_
    have heq : (⇑(wLinSpace μ u₀ u₁ ε hμ₀ hμ₁ hκ₀ hκ₁ hu₀ hu₁ hu₀r hu₁r hu₀s hu₁s)) =
        fun p : ℝ × ℝ ↦ if 1 ≤ p.1 then wLin μ u₀ u₁ ε p.1 p.2 else 0 := rfl
    rw [heq]
    exact weightedVal_wLin_le hu₀ hu₁ hu₀r hu₁r hC.2 ht hr0 hrt

end WeightedLinearEstimates

end Papers.arxiv_2608_29258

end
