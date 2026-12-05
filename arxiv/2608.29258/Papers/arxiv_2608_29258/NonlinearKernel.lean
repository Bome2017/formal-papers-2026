module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qianqian Li, Qiao Xin, Huicheng Yin, "Global small data radial symmetric solutions of 3D
semilinear Euler-Poisson-Darboux equations", arXiv:2608.29258, https://arxiv.org/abs/2608.29258v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_29258.Defs
public import Papers.arxiv_2608_29258.KernelEstimates
public import Papers.arxiv_2608_29258.WeightedSpace

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Nonlinear Integral Representations and Characteristic Kernel Bounds (`arXiv:2608.29258`, §4)

Regularity, symmetry, finite speed of propagation, and folded characteristic integral
representations for the nonlinear Riemann operator `nonlinOp`, together with characteristic kernel
and power-weight integral bounds for Section 4 of `arXiv:2608.29258`.

## Main declarations

* **Nonlinear operator regularity and folded representations**:
  `epdKernel_sub_self`, `deriv_epdKernel_neg`, `nonlinearSource_continuousOn`,
  `nonlinearSource_eq_zero_of_cone`, `psiNonlin_neg`, `psiNonlin_zero`, `psiNonlin_deriv_r`,
  `mul_nonlinOp_eq_psiNonlin`, `nonlinOp_even`, `nonlinOp_differentiable_mul`,
  `deriv_mul_nonlinOp`, `nonlinOp_continuousOn_deriv_mul`, `nonlinOp_continuousOn`,
  `nonlinOp_eq_zero_of_cone`, `inhom_odd_representation`, `inhom_odd_deriv_representation`,
  `nonlinear_representation_formula`, `nonlinear_deriv_representation_formula`,
  `nonlinear_sub_representation_formula`, `nonlinear_sub_deriv_representation_formula`.
* **Characteristic kernel & integral estimates**:
  `characteristic_kernel_outer_bounds`, `characteristic_kernel_inner_bounds`,
  `characteristic_kernel_inner_deriv_sub_bound`, `charIntegral`, `characteristic_integral_bound`.

## Source correspondence

* `Li-XinQ-Yin_F2_.tex` (§4):
  - `\label{lem:nonlinear-representation}` (`\eqref{qq:40}`, `\eqref{qq:42}`):
    `nonlinear_representation_formula`, `nonlinear_deriv_representation_formula`,
    `inhom_odd_representation`, `inhom_odd_deriv_representation`.
  - `\label{lem:characteristic-kernel}` (`\eqref{qq:45}`, `\eqref{qq:46}`):
    `characteristic_kernel_outer_bounds`, `characteristic_kernel_inner_bounds`.
  - `\label{lem:characteristic-integral}` (`\eqref{eq:Ij}`):
    `charIntegral`, `characteristic_integral_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2608_29258

/-! ### 1. Nonlinear Source, Regularity, and Folded Representations (§4, Lemma 4.1) -/

section NonlinearRepresentation

private lemma epdD_pos_triple {t s y : ℝ} (ht : 0 < t) (hs : 0 < s) (hy : y ^ 2 < t ^ 2 + s ^ 2) :
    0 < epdD t s y :=
  lt_of_lt_of_le (by positivity) (epdD_gt_two_mul hy).le

private lemma epdQ_gt_half_triple {t s y : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hy : y ^ 2 < t ^ 2 + s ^ 2) : 1 / 2 < epdQ t s y := by
  rw [epdQ_def, lt_div_iff₀ (by positivity)]; linarith [epdD_gt_two_mul hy]

/-- On the characteristic boundary `σ = t - s` (`t, s > 0`), `E_λ(t, s, t - s) = 4^λ`. -/
theorem epdKernel_sub_self (lam : ℝ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    epdKernel lam t s (t - s) = (4 : ℝ) ^ lam := by
  have hts : 0 < t * s := mul_pos ht hs
  rw [epdKernel_def, show epdD t s (t - s) = 4 * (t * s) by rw [epdD_def]; ring,
    show epdZ t s (t - s) = 0 by rw [epdZ_def]; simp, ordinaryHypergeometric_zero, mul_one,
    Real.mul_rpow (by norm_num) hts.le, ← mul_assoc, mul_right_comm ((t * s) ^ (-lam)),
    ← Real.rpow_add hts, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Oddness of `σ ↦ ∂_y E_λ(t, s, σ)` in the spatial offset variable. -/
theorem deriv_epdKernel_neg (lam t s σ : ℝ) :
    deriv (fun y ↦ epdKernel lam t s y) (-σ) = -deriv (fun y ↦ epdKernel lam t s y) σ := by
  have h := deriv_comp_neg (f := fun y ↦ epdKernel lam t s y) (x := σ)
  simp only [epdKernel_neg] at h; linarith

private lemma epdKernel_deriv_eq_on_cone (lam : ℝ) {t s y : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hy : y ^ 2 < t ^ 2 + s ^ 2) :
    HasDerivAt (fun z ↦ epdKernel lam t s z)
      ((4 : ℝ) ^ lam * deriv (epdAuxF lam) (epdQ t s y) * (-y / (2 * t * s))) y := by
  have hev : (fun z ↦ epdKernel lam t s z) =ᶠ[𝓝 y]
      fun z ↦ (4 : ℝ) ^ lam * epdAuxF lam (epdQ t s z) := by
    filter_upwards [(isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hy] with z hz
    exact epdKernel_eq_four_rpow_mul_epdAuxF lam ht hs (epdD_pos_triple ht hs hz)
  have hQ_mem := epdQ_gt_half_triple ht hs hy
  have hdF : HasDerivAt (epdAuxF lam) (deriv (epdAuxF lam) (epdQ t s y)) (epdQ t s y) :=
    (((epdAuxF_contDiffOn lam).differentiableOn (by simp) (epdQ t s y) hQ_mem).differentiableAt
      (isOpen_Ioi.mem_nhds hQ_mem)).hasDerivAt
  have hdQ : HasDerivAt (fun z ↦ epdQ t s z) (-y / (2 * t * s)) y := by
    rw [show (fun z ↦ epdQ t s z) = fun z ↦ ((t + s) ^ 2 - z ^ 2) / (4 * t * s) from
      funext fun z ↦ by rw [epdQ_def, epdD_def]]
    refine (((hasDerivAt_const y _).sub (by simpa using hasDerivAt_pow 2 y)).div_const
      (4 * t * s)).congr_deriv (by field_simp [ht.ne', hs.ne']; ring)
  exact (((hdF.comp y hdQ).const_mul ((4 : ℝ) ^ lam)).congr_deriv
    (mul_assoc _ _ _).symm).congr_of_eventuallyEq hev

private lemma epdKernel_contOn_triple (lam : ℝ) :
    let Ω : Set (ℝ × (ℝ × ℝ)) := { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 }
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ epdKernel lam q.1 q.2.1 q.2.2) Ω ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ deriv (fun y ↦ epdKernel lam q.1 q.2.1 y) q.2.2) Ω := by
  intro Ω
  have hD : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ epdD q.1 q.2.1 q.2.2) Ω :=
    (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ (q.1 + q.2.1) ^ 2 - q.2.2 ^ 2).continuousOn
      |>.congr fun q _ ↦ epdD_def q.1 q.2.1 q.2.2
  have hQ : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ epdQ q.1 q.2.1 q.2.2) Ω :=
    (hD.div (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ 4 * q.1 * q.2.1).continuousOn
      fun _ hq ↦ mul_ne_zero (mul_ne_zero four_ne_zero hq.1.ne') hq.2.1.ne').congr
      fun q _ ↦ epdQ_def q.1 q.2.1 q.2.2
  have hQm : MapsTo (fun q : ℝ × (ℝ × ℝ) ↦ epdQ q.1 q.2.1 q.2.2) Ω (Set.Ioi (1 / 2 : ℝ)) :=
    fun _ hq ↦ epdQ_gt_half_triple hq.1 hq.2.1 hq.2.2
  have hF0 := (epdAuxF_contDiffOn lam).continuousOn
  have hF1 := ((epdAuxF_contDiffOn lam).deriv_of_isOpen isOpen_Ioi (m := ∞)
    (by simp)).continuousOn
  refine ⟨(continuousOn_const.mul (hF0.comp hQ hQm)).congr fun q hq ↦
      epdKernel_eq_four_rpow_mul_epdAuxF lam hq.1 hq.2.1 (epdD_pos_triple hq.1 hq.2.1 hq.2.2), ?_⟩
  have hfac : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ -q.2.2 / (2 * q.1 * q.2.1)) Ω :=
    (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ -q.2.2).continuousOn.div
      (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ 2 * q.1 * q.2.1).continuousOn
      fun _ hq ↦ mul_ne_zero (mul_ne_zero two_ne_zero hq.1.ne') hq.2.1.ne'
  exact ((continuousOn_const.mul (hF1.comp hQ hQm)).mul hfac).congr fun q hq ↦
    (epdKernel_deriv_eq_on_cone lam hq.1 hq.2.1 hq.2.2).deriv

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
    (hHK.comp (s := Set.uIcc (0 : ℝ) 1)
      ((continuous_const (y := z)).prodMk continuous_id).continuousOn
      fun _ hθ ↦ ⟨hz, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hθ⟩).intervalIntegrable
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint x hxK) (hint x₀ hx₀K)]
  have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) 1, ‖H (x, θ) - H (x₀, θ)‖ ≤ ε / 2 := fun θ hθ ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hθ; rw [Real.norm_eq_abs, ← Real.dist_eq]
    refine (hδ (x, θ) ⟨hxK, hθ.1.le, hθ.2⟩ (x₀, θ) ⟨hx₀K, hθ.1.le, hθ.2⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg (x := x) (y := x₀))]
    exact lt_of_lt_of_le hdist (min_le_right _ _)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hle; linarith [show |1 - (0 : ℝ)| = 1 by norm_num]

private lemma inner_conv_continuousOn (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ K q.1 q.2.1 q.2.2)
      { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 })
    {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ)) :
    let S₃ : Set (ℝ × (ℝ × ℝ)) := { q | 1 ≤ q.1 ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ q.1 }
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦
      ∫ ρ in (q.2.1 - (q.1 - q.2.2))..(q.2.1 + (q.1 - q.2.2)),
        K q.1 q.2.2 (q.2.1 - ρ) * G q.2.2 ρ) S₃ := by
  intro S₃
  have hS₃ : IsClosed S₃ := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
      (isClosed_le (continuous_snd.comp continuous_snd) continuous_fst))
  let H : (ℝ × (ℝ × ℝ)) × ℝ → ℝ := fun p ↦
    K p.1.1 p.1.2.2 ((p.1.1 - p.1.2.2) * (1 - 2 * p.2)) *
      G p.1.2.2 (2 * (p.1.1 - p.1.2.2) * p.2 + (p.1.2.1 - (p.1.1 - p.1.2.2)))
  have hm : MapsTo (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦
      (p.1.1, (p.1.2.2, (p.1.1 - p.1.2.2) * (1 - 2 * p.2)))) (S₃ ×ˢ Set.Icc (0 : ℝ) 1)
      { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } := by
    rintro ⟨⟨t, _, s⟩, θ⟩ ⟨⟨ht, hs, _⟩, hθ0, hθ1⟩
    have hsq : ((t - s) * (1 - 2 * θ)) ^ 2 ≤ (t - s) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (t - s), show (1 - 2 * θ) ^ 2 ≤ 1 by nlinarith]
    exact ⟨by linarith, by linarith, by
      change ((t - s) * (1 - 2 * θ)) ^ 2 < t ^ 2 + s ^ 2; nlinarith⟩
  let g₁ : (ℝ × (ℝ × ℝ)) × ℝ → ℝ × (ℝ × ℝ) := fun p ↦
    (p.1.1, (p.1.2.2, (p.1.1 - p.1.2.2) * (1 - 2 * p.2)))
  let g₂ : (ℝ × (ℝ × ℝ)) × ℝ → ℝ × ℝ := fun p ↦
    (p.1.2.2, 2 * (p.1.1 - p.1.2.2) * p.2 + (p.1.2.1 - (p.1.1 - p.1.2.2)))
  have hg₁ : Continuous g₁ := by dsimp [g₁]; fun_prop
  have hg₂ : Continuous g₂ := by dsimp [g₂]; fun_prop
  have hH : ContinuousOn H (S₃ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hK.comp hg₁.continuousOn hm).mul
      (hG.comp hg₂.continuousOn fun _ hp ↦ ⟨hp.1.2.1, trivial⟩)
  have hc0 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ 2 * (q.1 - q.2.2)) S₃ := by fun_prop
  refine (hc0.mul (continuousOn_unitIntegral_of_isClosed hS₃ hH)).congr fun ⟨t, r, s⟩ _ ↦ ?_
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (f := fun ρ ↦ K t s (r - ρ) * G s ρ) (a := (0 : ℝ)) (b := 1) (2 * (t - s)) (r - (t - s))
  rw [smul_eq_mul, mul_zero, zero_add,
    show 2 * (t - s) * 1 + (r - (t - s)) = r + (t - s) by ring] at hsub
  rw [← hsub]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only [H]
  rw [show r - (2 * (t - s) * θ + (r - (t - s))) = (t - s) * (1 - 2 * θ) by ring]

private lemma deriv_integrand_continuousOn (lam : ℝ) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ)) :
    let S₃ : Set (ℝ × (ℝ × ℝ)) := { q | 1 ≤ q.1 ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ q.1 }
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦
      (4 : ℝ) ^ lam * (G q.2.2 (q.1 - q.2.2 + q.2.1) + G q.2.2 (q.1 - q.2.2 - q.2.1)) +
        ∫ ρ in (q.2.1 - (q.1 - q.2.2))..(q.2.1 + (q.1 - q.2.2)),
          deriv (fun z ↦ epdKernel lam q.1 q.2.2 z) (q.2.1 - ρ) * G q.2.2 ρ) S₃ := by
  intro S₃
  let gp : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (q.2.2, q.1 - q.2.2 + q.2.1)
  let gm : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (q.2.2, q.1 - q.2.2 - q.2.1)
  have hgp : Continuous gp := by dsimp [gp]; fun_prop
  have hgm : Continuous gm := by dsimp [gm]; fun_prop
  have hGp : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ G q.2.2 (q.1 - q.2.2 + q.2.1)) S₃ :=
    hG.comp hgp.continuousOn fun _ hq ↦ ⟨hq.2.1, trivial⟩
  have hGm : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ G q.2.2 (q.1 - q.2.2 - q.2.1)) S₃ :=
    hG.comp hgm.continuousOn fun _ hq ↦ ⟨hq.2.1, trivial⟩
  exact (continuousOn_const.mul (hGp.add hGm)).add
    (inner_conv_continuousOn (fun t s y ↦ deriv (fun z ↦ epdKernel lam t s z) y)
      (epdKernel_contOn_triple lam).2 hG)

private lemma hasDerivAt_inhom_integral (μ : ℝ) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hodd : ∀ s ρ, G s (-ρ) = -G s ρ) {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    HasDerivAt
      (fun y ↦ ∫ s in (1 : ℝ)..t, ∫ ρ in (y - (t - s))..(y + (t - s)),
        epdKernel (liouvilleLambda μ) t s (y - ρ) * G s ρ)
      (∫ s in (1 : ℝ)..t,
        ((4 : ℝ) ^ (liouvilleLambda μ) * (G s (t - s + r) + G s (t - s - r)) +
          ∫ ρ in (r - (t - s))..(r + (t - s)),
            deriv (fun z ↦ epdKernel (liouvilleLambda μ) t s z) (r - ρ) * G s ρ)) r := by
  let lam := liouvilleLambda μ
  obtain ⟨hK_c, hKd_c⟩ := epdKernel_contOn_triple lam
  have hd_in : ∀ s ∈ Set.Icc (1 : ℝ) t, ∀ r₀ : ℝ,
      HasDerivAt (fun y ↦ ∫ ρ in (y - (t - s))..(y + (t - s)), epdKernel lam t s (y - ρ) * G s ρ)
        ((4 : ℝ) ^ lam * (G s (t - s + r₀) + G s (t - s - r₀)) +
          ∫ ρ in (r₀ - (t - s))..(r₀ + (t - s)),
            deriv (fun z ↦ epdKernel lam t s z) (r₀ - ρ) * G s ρ) r₀ := by
    rintro s ⟨hs1, hst⟩ r₀
    have ht0 : 0 < t := by linarith
    have hs0 : 0 < s := by linarith
    let δ : ℝ := 1 / (4 * t); let A : ℝ := r₀ - (t - s) - δ; let B : ℝ := r₀ + (t - s) + δ
    have hδ : 0 < δ := by positivity
    have hdom : ∀ ρ ∈ Set.Icc A B, ∀ y ∈ Set.Icc (r₀ - δ) (r₀ + δ),
        (y - ρ) ^ 2 < t ^ 2 + s ^ 2 := fun ρ hρ y hy ↦ by
      have h2δ : 2 * δ ≤ 1 / 2 := by
        dsimp only [δ]; rw [show 2 * (1 / (4 * t)) = 1 / (2 * t) by ring]
        exact one_div_le_one_div_of_le two_pos (by linarith)
      have habs : |y - ρ| ≤ t - s + 2 * δ :=
        abs_le.mpr ⟨by dsimp [B] at hρ; linarith [hy.1, hρ.2],
          by dsimp [A] at hρ; linarith [hy.2, hρ.1]⟩
      have hsq : (y - ρ) ^ 2 ≤ (t - s + 2 * δ) ^ 2 := by rw [← sq_abs (y - ρ)]; gcongr
      have h4δ : 4 * δ * (t - s) ≤ 1 := calc
        4 * δ * (t - s) ≤ 4 * δ * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 := by dsimp [δ]; field_simp [ht0.ne']
      nlinarith [show 1 ≤ t * s by nlinarith]
    have hGs : Continuous (G s) := continuousOn_univ.mp <|
      hG.comp (by fun_prop : Continuous fun x : ℝ ↦ (s, x)).continuousOn fun _ _ ↦ ⟨hs1, trivial⟩
    let rect : Set (ℝ × ℝ) := Set.Icc A B ×ˢ Set.Icc (r₀ - δ) (r₀ + δ)
    have hm : MapsTo (fun q : ℝ × ℝ ↦ (t, (s, q.2 - q.1))) rect
        { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } :=
      fun q hq ↦ ⟨ht0, hs0, hdom q.1 hq.1 q.2 hq.2⟩
    have hmap_rect : Continuous (fun q : ℝ × ℝ ↦ (t, (s, q.2 - q.1))) := by fun_prop
    have hF : ContinuousOn (Function.uncurry fun ρ y ↦ epdKernel lam t s (y - ρ) * G s ρ) rect :=
      (hK_c.comp hmap_rect.continuousOn hm).mul (hGs.comp continuous_fst).continuousOn
    have hFt : ContinuousOn
        (Function.uncurry fun ρ y ↦ deriv (fun z ↦ epdKernel lam t s z) (y - ρ) * G s ρ) rect :=
      (hKd_c.comp hmap_rect.continuousOn hm).mul (hGs.comp continuous_fst).continuousOn
    have hnhds : ∀ᶠ y in 𝓝 r₀, y ∈ Set.Ioo (r₀ - δ) (r₀ + δ) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (r := fun y ↦ y - (t - s)) (s := fun y ↦ y + (t - s))
      (A := A) (B := B) (δ := δ) (t₀ := r₀) (r' := 1) (s' := 1) hδ hF hFt
      (fun ρ hρ y hy ↦ by
        have hd := epdKernel_deriv_eq_on_cone lam ht0 hs0 (hdom ρ hρ y hy)
        simpa [Function.comp_def, mul_one] using ((hd.congr_deriv hd.deriv.symm).comp y
          ((hasDerivAt_id y).sub_const ρ)).mul_const (G s ρ))
      (by filter_upwards [hnhds] with y hy; exact ⟨by dsimp [A]; linarith [hy.1],
        by dsimp [B]; linarith [hy.2]⟩)
      (by filter_upwards [hnhds] with y hy; exact ⟨by dsimp [A]; linarith [hy.1],
        by dsimp [B]; linarith [hy.2]⟩)
      (by simpa using (hasDerivAt_id r₀).sub_const (t - s))
      (by simpa using (hasDerivAt_id r₀).add_const (t - s))
    refine hleib.congr_deriv ?_
    rw [show r₀ - (r₀ + (t - s)) = -(t - s) by ring, epdKernel_neg,
      show r₀ - (r₀ - (t - s)) = t - s by ring, epdKernel_sub_self lam ht0 hs0,
      show r₀ + (t - s) = t - s + r₀ by ring]
    have hodd_r : -G s (r₀ - (t - s)) = G s (t - s - r₀) := by
      rw [← hodd s (r₀ - (t - s)), show -(r₀ - (t - s)) = t - s - r₀ by ring]
    linear_combination (4 : ℝ) ^ lam * hodd_r
  let R : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) t ×ˢ Set.Icc (r - 1) (r + 1)
  have hmap : MapsTo (fun q : ℝ × ℝ ↦ (t, (q.2, q.1))) R
      { p : ℝ × (ℝ × ℝ) | 1 ≤ p.1 ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ p.1 } := fun _ hq ↦ ⟨ht, hq.1.1, hq.1.2⟩
  let F_out : ℝ → ℝ → ℝ := fun s y ↦
    ∫ ρ in (y - (t - s))..(y + (t - s)), epdKernel lam t s (y - ρ) * G s ρ
  let Ft_out : ℝ → ℝ → ℝ := fun s y ↦
    (4 : ℝ) ^ lam * (G s (t - s + y) + G s (t - s - y)) +
      ∫ ρ in (y - (t - s))..(y + (t - s)), deriv (fun z ↦ epdKernel lam t s z) (y - ρ) * G s ρ
  have hmap_c : Continuous (fun q : ℝ × ℝ ↦ (t, (q.2, q.1))) := by fun_prop
  have hF_out : ContinuousOn (Function.uncurry F_out) R :=
    ((inner_conv_continuousOn (epdKernel lam) hK_c hG).comp hmap_c.continuousOn hmap).congr
      fun _ _ ↦ rfl
  have hFt_out : ContinuousOn (Function.uncurry Ft_out) R :=
    ((deriv_integrand_continuousOn lam hG).comp hmap_c.continuousOn hmap).congr
      fun _ _ ↦ rfl
  have hd_out := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (F := F_out) (Ft := Ft_out) (A := 1) (B := t) (δ := 1) (a := 1) (t₀ := r)
    (s := fun _ ↦ t) (s' := 0) one_pos hF_out hFt_out (fun s hs y _ ↦ hd_in s hs y) ⟨le_rfl, ht⟩
    (Eventually.of_forall fun _ ↦ ⟨ht, le_rfl⟩) (hasDerivAt_const r t)
  exact hd_out.congr_deriv (by simp [Ft_out, lam])

private lemma integral_odd_kernel_folding (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ K q.1 q.2.1 q.2.2)
      { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 })
    {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hodd : ∀ s ρ, G s (-ρ) = -G s ρ) {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r) (_hrt : r ≤ t) :
    (∫ s in (1 : ℝ)..t, ∫ ρ in (r - (t - s))..(r + (t - s)), K t s (r - ρ) * G s ρ) =
      (∫ s in (1 : ℝ)..t, ∫ q in |t - s - r|..(t - s + r), K t s (r - q) * G s q) +
        ∫ s in (1 : ℝ)..max 1 (t - r), ∫ q in (0 : ℝ)..(t - s - r),
          (K t s (r - q) - K t s (r + q)) * G s q := by
  let I_all : ℝ → ℝ := fun s ↦ ∫ ρ in (r - (t - s))..(r + (t - s)), K t s (r - ρ) * G s ρ
  let I_out : ℝ → ℝ := fun s ↦ ∫ q in |t - s - r|..(t - s + r), K t s (r - q) * G s q
  let I_in : ℝ → ℝ := fun s ↦ ∫ q in (0 : ℝ)..(t - s - r), (K t s (r - q) - K t s (r + q)) * G s q
  have hint_q : ∀ s ∈ Set.Icc (1 : ℝ) t, ∀ sgn a b : ℝ, |sgn| = 1 → a ≤ b →
      |r + sgn * a| ≤ t - s → |r + sgn * b| ≤ t - s →
      IntervalIntegrable (fun q ↦ K t s (r + sgn * q) * G s q) volume a b := by
    intro s hs sgn a b hsgn hab ha hb
    have hc : ContinuousOn (fun q ↦ K t s (r + sgn * q) * G s q) (Set.Icc a b) := by
      let gK : ℝ → ℝ × (ℝ × ℝ) := fun q ↦ (t, (s, r + sgn * q))
      let gG : ℝ → ℝ × ℝ := fun q ↦ (s, q)
      have hgK : Continuous gK := by dsimp [gK]; fun_prop
      have hgG : Continuous gG := by dsimp [gG]; fun_prop
      refine (hK.comp hgK.continuousOn (s := Set.Icc a b) fun q hq ↦
        ⟨by linarith, by linarith [hs.1], ?_⟩).mul
        (hG.comp hgG.continuousOn (s := Set.Icc a b) fun _ _ ↦ ⟨hs.1, trivial⟩)
      have hy : |r + sgn * q| ≤ t - s := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl
        · exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, hq.1],
            by linarith [(abs_le.mp hb).2, hq.2]⟩
        · exact abs_le.mpr ⟨by linarith [(abs_le.mp hb).1, hq.2],
            by linarith [(abs_le.mp ha).2, hq.1]⟩
      have hsq : (r + sgn * q) ^ 2 ≤ (t - s) ^ 2 := by rw [← sq_abs (r + _)]; gcongr
      change (r + sgn * q) ^ 2 < t ^ 2 + s ^ 2; nlinarith [hs.1]
    exact (Set.uIcc_of_le hab ▸ hc).intervalIntegrable
  have hslice : ∀ s ∈ Set.Icc (1 : ℝ) t,
      I_all s = if t - s ≤ r then I_out s else I_out s + I_in s := fun s hs ↦ by
    let L := t - s
    dsimp only [I_all, I_out, I_in]; change (∫ ρ in (r - L)..(r + L), _) = _
    split_ifs with hLr
    · rw [abs_of_nonpos (by linarith : L - r ≤ 0), show -(L - r) = r - L by ring, add_comm L r]
    · push Not at hLr
      have hm : ∀ a b : ℝ, a ≤ b → |r - a| ≤ L → |r - b| ≤ L →
          IntervalIntegrable (fun q ↦ K t s (r - q) * G s q) volume a b := fun a b hab ha hb ↦ by
        have ha' : |r + (-1) * a| ≤ t - s := by simpa [neg_one_mul, ← sub_eq_add_neg] using ha
        have hb' : |r + (-1) * b| ≤ t - s := by simpa [neg_one_mul, ← sub_eq_add_neg] using hb
        have heq : (fun q ↦ K t s (r - q) * G s q) = fun q ↦ K t s (r + (-1) * q) * G s q :=
          funext fun q ↦ by rw [neg_one_mul, ← sub_eq_add_neg]
        rw [heq]
        exact hint_q s hs (-1) a b (by norm_num) hab ha' hb'
      have hp : IntervalIntegrable (fun q ↦ K t s (r + q) * G s q) volume 0 (L - r) := by
        simpa using hint_q s hs 1 0 (L - r) (by norm_num) (by linarith)
          (by simp [abs_of_nonneg hr0]; linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
        (hm (r - L) 0 (by linarith) (by simp [abs_of_nonneg (by linarith : 0 ≤ L)])
          (by simp [abs_of_nonneg hr0]; linarith))
        (hm 0 (L + r) (by linarith) (by simp [abs_of_nonneg hr0]; linarith)
          (by rw [show r - (L + r) = -L by ring, abs_neg, abs_of_nonneg (by linarith)]))).symm
      have hneg : (∫ ρ in (r - L)..0, K t s (r - ρ) * G s ρ) =
          -∫ q in (0 : ℝ)..(L - r), K t s (r + q) * G s q := by
        have hc : (∫ ρ in (r - L)..0, K t s (r - ρ) * G s ρ) =
            ∫ ρ in (r - L)..0, (fun q ↦ -(K t s (r + q) * G s q)) (-ρ) :=
          intervalIntegral.integral_congr fun _ _ ↦ by simp [hodd, sub_eq_add_neg]
        rw [hc, intervalIntegral.integral_comp_neg (f := fun q ↦ -(K t s (r + q) * G s q)),
          neg_zero, show -(r - L) = L - r by ring, intervalIntegral.integral_neg]
      have hsp2 := (intervalIntegral.integral_add_adjacent_intervals
        (hm 0 (L - r) (by linarith) (by simp [abs_of_nonneg hr0]; linarith)
          (abs_le.mpr ⟨by linarith, by linarith⟩))
        (hm (L - r) (L + r) (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
          (by rw [show r - (L + r) = -L by ring, abs_neg, abs_of_nonneg (by linarith)]))).symm
      have hsub : (∫ q in (0 : ℝ)..(L - r), (K t s (r - q) - K t s (r + q)) * G s q) =
          (∫ q in (0 : ℝ)..(L - r), K t s (r - q) * G s q) -
            ∫ q in (0 : ℝ)..(L - r), K t s (r + q) * G s q := by
        simp_rw [sub_mul]; exact intervalIntegral.integral_sub
          (hm 0 (L - r) (by linarith) (by simp [abs_of_nonneg hr0]; linarith)
            (abs_le.mpr ⟨by linarith, by linarith⟩)) hp
      rw [show r + L = L + r by ring, abs_of_pos (by linarith : 0 < L - r)]; linarith
  have hcont_seg : ∀ (J sgn : ℝ) (a b : ℝ → ℝ), J ≤ t → Continuous a → Continuous b →
      (∀ s ∈ Set.Icc 1 J, |r + sgn * a s| ≤ t - s ∧ |r + sgn * b s| ≤ t - s) →
      ContinuousOn (fun s ↦ ∫ q in (a s)..(b s), K t s (r + sgn * q) * G s q) (Set.Icc 1 J) := by
    intro J sgn a b hJt ha hb hab
    let gq : ℝ × ℝ → ℝ := fun p ↦ (b p.1 - a p.1) * p.2 + a p.1
    have hgq : Continuous gq := by dsimp [gq]; fun_prop
    let H : ℝ × ℝ → ℝ := fun p ↦ K t p.1 (r + sgn * gq p) * G p.1 (gq p)
    have hm : MapsTo (fun p : ℝ × ℝ ↦ (t, (p.1, r + sgn * gq p)))
        (Set.Icc 1 J ×ˢ Set.Icc (0 : ℝ) 1)
        { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } := by
      rintro ⟨s, θ⟩ ⟨hs, hθ0, hθ1⟩
      obtain ⟨ha_bd, hb_bd⟩ := hab s hs
      have hy : |r + sgn * gq (s, θ)| ≤ t - s := by
        rw [show r + sgn * gq (s, θ) = (1 - θ) * (r + sgn * a s) + θ * (r + sgn * b s) by
          dsimp [gq]; ring]
        calc |(1 - θ) * (r + sgn * a s) + θ * (r + sgn * b s)|
            ≤ (1 - θ) * |r + sgn * a s| + θ * |r + sgn * b s| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
          _ ≤ (1 - θ) * (t - s) + θ * (t - s) := by gcongr
          _ = t - s := by ring
      have hsq : (r + sgn * gq (s, θ)) ^ 2 ≤ (t - s) ^ 2 := by rw [← sq_abs (r + _)]; gcongr
      exact ⟨by linarith, by linarith [hs.1], by
        change (r + sgn * gq (s, θ)) ^ 2 < t ^ 2 + s ^ 2; nlinarith [hs.1]⟩
    let gK' : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun p ↦ (t, (p.1, r + sgn * gq p))
    have hgK' : Continuous gK' := by dsimp [gK']; fun_prop
    have hH : ContinuousOn H (Set.Icc 1 J ×ˢ Set.Icc (0 : ℝ) 1) :=
      (hK.comp hgK'.continuousOn hm).mul
        (hG.comp (continuous_fst.prodMk hgq).continuousOn fun _ hp ↦ ⟨hp.1.1, trivial⟩)
    refine (((hb.sub ha).continuousOn).mul
      (continuousOn_unitIntegral_of_isClosed isClosed_Icc hH)).congr fun s _ ↦ ?_
    have hsub := intervalIntegral.smul_integral_comp_mul_add
      (f := fun q ↦ K t s (r + sgn * q) * G s q) (a := (0 : ℝ)) (b := 1) (b s - a s) (a s)
    rw [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hsub
    exact hsub.symm
  have hI_all_c : ContinuousOn I_all (Set.Icc (1 : ℝ) t) :=
    (inner_conv_continuousOn K hK hG).comp
      (by fun_prop : Continuous fun s : ℝ ↦ (t, (r, s))).continuousOn
      fun _ hs ↦ ⟨ht, hs.1, hs.2⟩
  have hI_out_c : ContinuousOn I_out (Set.Icc (1 : ℝ) t) := by
    refine (hcont_seg t (-1) (fun s ↦ |t - s - r|) (fun s ↦ t - s + r) le_rfl
      (by fun_prop) (by fun_prop) fun s hs ↦ ?_).congr fun s _ ↦
      intervalIntegral.integral_congr fun q _ ↦ by simp only [neg_one_mul, ← sub_eq_add_neg]
    have h1 : r - (t - s) ≤ |t - s - r| := by
      rw [show r - (t - s) = -(t - s - r) by ring]; exact neg_le_abs _
    have h2 : |t - s - r| ≤ t - s + r := abs_le.mpr ⟨by linarith [hs.2], by linarith⟩
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by
      rw [show r + -1 * (t - s + r) = -(t - s) by ring, abs_neg,
        abs_of_nonneg (by linarith [hs.2])]⟩
  let m : ℝ := max 1 (t - r)
  have hm1 : 1 ≤ m := le_max_left _ _; have hmt : m ≤ t := max_le ht (by linarith)
  have hint_all : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ t → IntervalIntegrable I_all volume a b :=
    fun a b ha hab hb ↦
      (hI_all_c.mono (Set.uIcc_of_le hab ▸ Set.Icc_subset_Icc ha hb)).intervalIntegrable
  have hint_out : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ t → IntervalIntegrable I_out volume a b :=
    fun a b ha hab hb ↦
      (hI_out_c.mono (Set.uIcc_of_le hab ▸ Set.Icc_subset_Icc ha hb)).intervalIntegrable
  have hright : (∫ s in m..t, I_all s) = ∫ s in m..t, I_out s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hmt] at hs
      have hsm : t - r ≤ s := (le_max_right 1 (t - r)).trans hs.1
      rw [hslice s ⟨hm1.trans hs.1, hs.2⟩]; split_ifs <;> [rfl; linarith]
  have hleft : (∫ s in (1 : ℝ)..m, I_all s) =
      (∫ s in (1 : ℝ)..m, I_out s) + ∫ s in (1 : ℝ)..m, I_in s := by
    rcases le_or_gt (t - r) 1 with htr1 | htr1
    · simp [m, max_eq_left htr1]
    · rw [show m = t - r from max_eq_right htr1.le]
      have hcm := hcont_seg (t - r) (-1) (fun _ ↦ 0) (fun s ↦ t - s - r) (by linarith)
        continuous_const (by fun_prop) fun s hs ↦
        ⟨by simp [abs_of_nonneg hr0]; linarith [hs.2],
          abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.2]⟩⟩
      have hcp := hcont_seg (t - r) 1 (fun _ ↦ 0) (fun s ↦ t - s - r) (by linarith)
        continuous_const (by fun_prop) fun s hs ↦
        ⟨by simp [abs_of_nonneg hr0]; linarith [hs.2],
          abs_le.mpr ⟨by linarith [hs.2], by linarith⟩⟩
      have hI_in_c : ContinuousOn I_in (Set.Icc 1 (t - r)) := (hcm.sub hcp).congr fun s hs ↦ by
        simp only [Pi.sub_apply, I_in]
        have hm_i := hint_q s ⟨hs.1, by linarith [hs.2]⟩ (-1) 0 (t - s - r) (by norm_num)
          (by linarith [hs.2]) (by simp [abs_of_nonneg hr0]; linarith [hs.2])
          (abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.2]⟩)
        have hp_i := hint_q s ⟨hs.1, by linarith [hs.2]⟩ 1 0 (t - s - r) (by norm_num)
          (by linarith [hs.2]) (by simp [abs_of_nonneg hr0]; linarith [hs.2])
          (abs_le.mpr ⟨by linarith [hs.2], by linarith⟩)
        rw [← intervalIntegral.integral_sub hm_i hp_i]
        exact intervalIntegral.integral_congr fun q _ ↦ by
          simp only [neg_one_mul, one_mul, ← sub_eq_add_neg]; ring
      have heq_in : ∀ s ∈ Set.uIcc (1 : ℝ) (t - r), I_all s = I_out s + I_in s := fun s hs ↦ by
        rw [Set.uIcc_of_le htr1.le] at hs; rw [hslice s ⟨hs.1, by linarith [hs.2]⟩]
        split_ifs with hsr
        · simp [I_in, show t - s - r = 0 by linarith [hs.2]]
        · rfl
      rw [intervalIntegral.integral_congr heq_in,
        intervalIntegral.integral_add (hint_out 1 (t - r) le_rfl htr1.le (by linarith))
          (Set.uIcc_of_le htr1.le ▸ hI_in_c).intervalIntegrable]
  linarith [(intervalIntegral.integral_add_adjacent_intervals
    (hint_all 1 m le_rfl hm1 hmt) (hint_all m t hm1 hmt le_rfl)).symm,
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_out 1 m le_rfl hm1 hmt) (hint_out m t hm1 hmt le_rfl)).symm]

/-- Folded inhomogeneous integral representation for any continuous spatially odd source `G`. -/
theorem inhom_odd_representation (μ : ℝ) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hodd : ∀ s ρ, G s (-ρ) = -G s ρ) {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    (∫ s in (1 : ℝ)..t, ∫ ρ in (r - (t - s))..(r + (t - s)),
      epdKernel (liouvilleLambda μ) t s (r - ρ) * G s ρ) =
      (∫ s in (1 : ℝ)..t, ∫ q in |t - s - r|..(t - s + r),
        epdKernel (liouvilleLambda μ) t s (r - q) * G s q) +
      ∫ s in (1 : ℝ)..max 1 (t - r), ∫ q in (0 : ℝ)..(t - s - r),
        (epdKernel (liouvilleLambda μ) t s (r - q) -
          epdKernel (liouvilleLambda μ) t s (r + q)) * G s q :=
  integral_odd_kernel_folding (epdKernel (liouvilleLambda μ))
    (epdKernel_contOn_triple (liouvilleLambda μ)).1 hG hodd ht hr0 hrt

/-- Folded radial-derivative representation for any continuous spatially odd source `G`. -/
theorem inhom_odd_deriv_representation (μ : ℝ) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hodd : ∀ s ρ, G s (-ρ) = -G s ρ) {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    HasDerivAt
      (fun y ↦ ∫ s in (1 : ℝ)..t, ∫ ρ in (y - (t - s))..(y + (t - s)),
        epdKernel (liouvilleLambda μ) t s (y - ρ) * G s ρ)
      ((4 : ℝ) ^ (liouvilleLambda μ) *
        (∫ s in (1 : ℝ)..t, (G s (t - s + r) + G s (t - s - r))) +
      (∫ s in (1 : ℝ)..t, ∫ q in |t - s - r|..(t - s + r),
        deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - q) * G s q) +
      ∫ s in (1 : ℝ)..max 1 (t - r), ∫ q in (0 : ℝ)..(t - s - r),
        (deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - q) -
          deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r + q)) * G s q) r := by
  let lam := liouvilleLambda μ
  obtain ⟨_, hKd_c⟩ := epdKernel_contOn_triple lam
  refine (hasDerivAt_inhom_integral μ hG hodd ht r).congr_deriv ?_
  let gp1 : ℝ → ℝ × ℝ := fun s ↦ (s, t - s + r)
  let gm1 : ℝ → ℝ × ℝ := fun s ↦ (s, t - s - r)
  have hgp1 : Continuous gp1 := by dsimp [gp1]; fun_prop
  have hgm1 : Continuous gm1 := by dsimp [gm1]; fun_prop
  have hint1 : IntervalIntegrable
      (fun s ↦ (4 : ℝ) ^ lam * (G s (t - s + r) + G s (t - s - r))) volume 1 t :=
    (Set.uIcc_of_le ht ▸ continuousOn_const.mul
      ((hG.comp hgp1.continuousOn (s := Set.Icc 1 t) fun _ hs ↦ ⟨hs.1, trivial⟩).add
        (hG.comp hgm1.continuousOn (s := Set.Icc 1 t) fun _ hs ↦
          ⟨hs.1, trivial⟩))).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun s ↦ ∫ ρ in (r - (t - s))..(r + (t - s)),
        deriv (fun z ↦ epdKernel lam t s z) (r - ρ) * G s ρ) volume 1 t :=
    (Set.uIcc_of_le ht ▸ (inner_conv_continuousOn
      (fun t s y ↦ deriv (fun z ↦ epdKernel lam t s z) y) hKd_c hG).comp
      (by fun_prop : Continuous fun s : ℝ ↦ (t, (r, s))).continuousOn
      (s := Set.Icc (1 : ℝ) t) fun _ hs ↦ ⟨ht, hs.1, hs.2⟩).intervalIntegrable
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    integral_odd_kernel_folding (fun t s y ↦ deriv (fun z ↦ epdKernel lam t s z) y)
      hKd_c hG hodd ht hr0 hrt, add_assoc]

/-- Joint continuity of `G_w(s, ρ) = ρ s^(-β) |w(s, |ρ|)|^p` on `[1, ∞) × ℝ` for any continuous
`w` on `[1, ∞) × ℝ` and `p ≥ 0`. -/
theorem nonlinearSource_continuousOn_of_continuousOn (μ : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {w : ℝ × ℝ → ℝ} (hw : ContinuousOn w (Set.Ici (1 : ℝ) ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ nonlinearSource μ p w q.1 q.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  let S : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
  have hs_pow : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ (-nonlinearBeta μ p)) S :=
    continuousOn_fst.rpow_const fun q hq ↦ Or.inl (by linarith [show 1 ≤ q.1 from hq.1])
  have hw_abs : ContinuousOn (fun q : ℝ × ℝ ↦ |w (q.1, |q.2|)|) S :=
    continuous_abs.comp_continuousOn (hw.comp
      (continuousOn_fst.prodMk (continuous_abs.comp_continuousOn continuousOn_snd))
      fun _ hq ↦ ⟨hq.1, trivial⟩)
  exact ((continuousOn_snd.mul hs_pow).mul (hw_abs.rpow_const fun _ _ ↦ Or.inr hp)).congr
    fun q _ ↦ nonlinearSource_def μ p w q.1 q.2

/-- Joint continuity of `G_w(s, ρ) = ρ s^(-β) |w(s, |ρ|)|^p` on `[1, ∞) × ℝ` for `p ≥ 0`. -/
theorem nonlinearSource_continuousOn {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (w : WeightedRadialSpace κ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ nonlinearSource μ p w q.1 q.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
  nonlinearSource_continuousOn_of_continuousOn μ hp w.continuousOn

/-- Vanishing of `G_w(s, ρ)` outside the open light cone `{|ρ| < s}` when `p > 0` and `s ≥ 1`. -/
theorem nonlinearSource_eq_zero_of_cone {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 0 < p)
    (w : WeightedRadialSpace κ) {s ρ : ℝ} (hs : 1 ≤ s) (hρ : s ≤ |ρ|) :
    nonlinearSource μ p w s ρ = 0 := by
  have hw0 : w (s, |ρ|) = 0 := by
    have hcont : Continuous (fun y ↦ w (s, y)) := continuousOn_univ.mp <|
      w.continuousOn.comp (by fun_prop : Continuous fun y : ℝ ↦ (s, y)).continuousOn
        fun _ _ ↦ ⟨hs, trivial⟩
    have harg : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) * |ρ|) atTop (𝓝 |ρ|) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const |ρ|
    refine tendsto_nhds_unique (hcont.continuousAt.tendsto.comp harg)
      (tendsto_const_nhds.congr fun n ↦ (w.support_cone hs ?_).symm)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [abs_mul, abs_abs, abs_of_pos (by linarith)]; nlinarith
  rw [nonlinearSource_def, hw0, abs_zero, Real.zero_rpow hp.ne', mul_zero]

/-- Odd radial symmetry `ψ_nonlin(t, -r) = -ψ_nonlin(t, r)`. -/
theorem psiNonlin_neg (μ p : ℝ) (w : ℝ × ℝ → ℝ) (t r : ℝ) :
    psiNonlin μ p w t (-r) = -psiNonlin μ p w t r := by
  rw [psiNonlin_def, psiNonlin_def]
  have hinner : ∀ s : ℝ,
      (∫ ρ in (-r - (t - s))..(-r + (t - s)),
        epdKernel (liouvilleLambda μ) t s (-r - ρ) * nonlinearSource μ p w s ρ) =
      -∫ ρ in (r - (t - s))..(r + (t - s)),
        epdKernel (liouvilleLambda μ) t s (r - ρ) * nonlinearSource μ p w s ρ := fun s ↦ by
    let F : ℝ → ℝ := fun σ ↦
      epdKernel (liouvilleLambda μ) t s (-r + σ) * nonlinearSource μ p w s (-σ)
    have hc : (∫ ρ in (-r - (t - s))..(-r + (t - s)),
          epdKernel (liouvilleLambda μ) t s (-r - ρ) * nonlinearSource μ p w s ρ) =
        ∫ ρ in (-r - (t - s))..(-r + (t - s)), F (-ρ) :=
      intervalIntegral.integral_congr fun _ _ ↦ by simp [F, sub_eq_add_neg]
    rw [hc, intervalIntegral.integral_comp_neg (f := F),
      show -(-r + (t - s)) = r - (t - s) by ring, show -(-r - (t - s)) = r + (t - s) by ring]
    simp only [F, show ∀ σ : ℝ, -r + σ = -(r - σ) from fun _ ↦ by ring,
      epdKernel_neg, nonlinearSource_neg, mul_neg, intervalIntegral.integral_neg]
  simp_rw [hinner, intervalIntegral.integral_neg]; ring

/-- Vanishing of `ψ_nonlin(t, 0)`. -/
@[simp]
theorem psiNonlin_zero (μ p : ℝ) (w : ℝ × ℝ → ℝ) (t : ℝ) :
    psiNonlin μ p w t 0 = 0 := by
  have h := psiNonlin_neg μ p w t 0; rw [neg_zero] at h; linarith

/-- Radial Leibniz derivative formula for `ψ_nonlin(t, ·)` for any continuous `w` on `[1, ∞) × ℝ`
when `t ≥ 1` and `p ≥ 0`. -/
theorem psiNonlin_deriv_r_of_continuousOn (μ : ℝ) {p : ℝ} (hp : 0 ≤ p) {w : ℝ × ℝ → ℝ}
    (hw : ContinuousOn w (Set.Ici (1 : ℝ) ×ˢ Set.univ)) {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    HasDerivAt (fun y ↦ psiNonlin μ p w t y)
      (epdConst (liouvilleLambda μ) *
        ∫ s in (1 : ℝ)..t,
          ((4 : ℝ) ^ (liouvilleLambda μ) *
            (nonlinearSource μ p w s (t - s + r) + nonlinearSource μ p w s (t - s - r)) +
            ∫ ρ in (r - (t - s))..(r + (t - s)),
              deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - ρ) *
                nonlinearSource μ p w s ρ)) r :=
  ((hasDerivAt_inhom_integral μ (nonlinearSource_continuousOn_of_continuousOn μ hp hw)
    (nonlinearSource_neg μ p w) ht r).const_mul
    (epdConst (liouvilleLambda μ))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ psiNonlin_def μ p w t y)

/-- Radial Leibniz derivative formula for `ψ_nonlin(t, ·)` when `t ≥ 1` and `p ≥ 0`. -/
theorem psiNonlin_deriv_r {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 0 ≤ p) (w : WeightedRadialSpace κ)
    {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    HasDerivAt (fun y ↦ psiNonlin μ p w t y)
      (epdConst (liouvilleLambda μ) *
        ∫ s in (1 : ℝ)..t,
          ((4 : ℝ) ^ (liouvilleLambda μ) *
            (nonlinearSource μ p w s (t - s + r) + nonlinearSource μ p w s (t - s - r)) +
            ∫ ρ in (r - (t - s))..(r + (t - s)),
              deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - ρ) *
                nonlinearSource μ p w s ρ)) r :=
  psiNonlin_deriv_r_of_continuousOn μ hp w.continuousOn ht r

/-- Exact radial product identity `r * (T w)(t, r) = ψ_nonlin(t, r)`. -/
theorem mul_nonlinOp_eq_psiNonlin (μ p : ℝ) (w : ℝ × ℝ → ℝ) (t r : ℝ) :
    r * nonlinOp μ p w t r = psiNonlin μ p w t r := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [nonlinOp_of_ne_zero μ p w t hr]; field_simp [hr]

/-- Even radial symmetry `(T w)(t, -r) = (T w)(t, r)`. -/
theorem nonlinOp_even (μ p : ℝ) (w : ℝ × ℝ → ℝ) (t r : ℝ) :
    nonlinOp μ p w t (-r) = nonlinOp μ p w t r := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [nonlinOp_of_ne_zero μ p w t (neg_ne_zero.mpr hr), nonlinOp_of_ne_zero μ p w t hr,
      psiNonlin_neg]; ring

/-- Differentiability of `r ↦ r * (T w)(t, r)` on `ℝ` for every `t ≥ 1` and `p ≥ 0`. -/
theorem nonlinOp_differentiable_mul {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (w : WeightedRadialSpace κ) {t : ℝ} (ht : 1 ≤ t) :
    Differentiable ℝ (fun r ↦ r * nonlinOp μ p w t r) := by
  rw [show (fun r ↦ r * nonlinOp μ p w t r) = fun r ↦ psiNonlin μ p w t r from
    funext fun r ↦ mul_nonlinOp_eq_psiNonlin μ p w t r]
  exact fun r ↦ (psiNonlin_deriv_r μ hp w ht r).differentiableAt

/-- Identity `∂_r(r (T w)(t, r)) = ∂_r ψ_nonlin(t, r)`. -/
theorem deriv_mul_nonlinOp (μ p : ℝ) (w : ℝ × ℝ → ℝ) (t r : ℝ) :
    deriv (fun y ↦ y * nonlinOp μ p w t y) r = deriv (fun y ↦ psiNonlin μ p w t y) r := by
  rw [show (fun y ↦ y * nonlinOp μ p w t y) = fun y ↦ psiNonlin μ p w t y from
    funext fun y ↦ mul_nonlinOp_eq_psiNonlin μ p w t y]

/-- Joint continuity of `(t, r) ↦ ∂_r(r (T w)(t, r))` on `[1, ∞) × ℝ` for `p ≥ 0`. -/
theorem nonlinOp_continuousOn_deriv_mul {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (w : WeightedRadialSpace κ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ y * nonlinOp μ p w q.1 y) q.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  let S₂ : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
  have hS₂ : IsClosed S₂ := (isClosed_le continuous_const continuous_id).prod isClosed_univ
  have hΦ := deriv_integrand_continuousOn (liouvilleLambda μ) (nonlinearSource_continuousOn μ hp w)
  have hH := hΦ.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦
    (q.1.1, (q.1.2, (q.1.1 - 1) * q.2 + 1))).continuousOn
    (s := S₂ ×ˢ Set.Icc (0 : ℝ) 1) fun ⟨⟨t, _⟩, θ⟩ ⟨⟨ht, _⟩, hθ0, hθ1⟩ ↦ by
      have ht1 : 1 ≤ t := ht; exact ⟨ht1, by nlinarith, by nlinarith⟩
  refine (((continuous_const (y := epdConst (liouvilleLambda μ))).continuousOn).mul
    (((continuous_fst.sub (continuous_const (y := (1 : ℝ)))).continuousOn).mul
      (continuousOn_unitIntegral_of_isClosed hS₂ hH))).congr fun ⟨t, r⟩ hq ↦ ?_
  rw [deriv_mul_nonlinOp, (psiNonlin_deriv_r μ hp w hq.1 r).deriv]; congr 1
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (f := fun s ↦ (4 : ℝ) ^ (liouvilleLambda μ) *
      (nonlinearSource μ p w s (t - s + r) + nonlinearSource μ p w s (t - s - r)) +
      ∫ ρ in (r - (t - s))..(r + (t - s)),
        deriv (fun z ↦ epdKernel (liouvilleLambda μ) t s z) (r - ρ) * nonlinearSource μ p w s ρ)
    (a := (0 : ℝ)) (b := 1) (t - 1) 1
  rw [smul_eq_mul, mul_zero, zero_add, show (t - 1) * 1 + 1 = t by ring] at hsub
  exact hsub.symm

/-- Joint continuity of `(t, r) ↦ (T w)(t, r)` on `[1, ∞) × ℝ` for `p ≥ 0`. -/
theorem nonlinOp_continuousOn {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 0 ≤ p) (w : WeightedRadialSpace κ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ nonlinOp μ p w q.1 q.2) (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  let S₂ : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
  have hS₂ : IsClosed S₂ := (isClosed_le continuous_const continuous_id).prod isClosed_univ
  have hd_cont := nonlinOp_continuousOn_deriv_mul μ hp w
  let H : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ deriv (fun y ↦ y * nonlinOp μ p w q.1.1 y) (q.2 * q.1.2)
  have hmap : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2 * q.1.2)) := by fun_prop
  have hH : ContinuousOn H (S₂ ×ˢ Set.Icc (0 : ℝ) 1) :=
    hd_cont.comp hmap.continuousOn fun q hq ↦ ⟨hq.1.1, trivial⟩
  refine (continuousOn_unitIntegral_of_isClosed hS₂ hH).congr fun ⟨t, r⟩ hq ↦ ?_
  have ht : 1 ≤ t := hq.1
  by_cases hr : r = 0
  · subst hr
    simp only [H, mul_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    rw [deriv_mul_nonlinOp, nonlinOp_def]; simp
  · rw [nonlinOp_of_ne_zero μ p w t hr]
    have hd_r : Continuous (fun y ↦ deriv (fun z ↦ psiNonlin μ p w t z) y) := by
      rw [← continuousOn_univ]
      exact (hd_cont.comp (by fun_prop : Continuous fun y : ℝ ↦ (t, y)).continuousOn
        fun _ _ ↦ ⟨ht, trivial⟩).congr fun y _ ↦ (deriv_mul_nonlinOp μ p w t y).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (psiNonlin_deriv_r μ hp w ht y).congr_deriv
        (psiNonlin_deriv_r μ hp w ht y).deriv.symm) (hd_r.intervalIntegrable 0 r)
    rw [psiNonlin_zero, sub_zero] at hftc
    have hcomp := intervalIntegral.smul_integral_comp_mul_add
      (f := fun y ↦ deriv (fun z ↦ psiNonlin μ p w t z) y) (a := (0 : ℝ)) (b := 1) r 0
    simp only [smul_eq_mul, mul_zero, mul_one, add_zero] at hcomp; rw [hftc] at hcomp
    have hcongr : (∫ θ in (0 : ℝ)..1, H ((t, r), θ)) =
        ∫ θ in (0 : ℝ)..1, deriv (fun z ↦ psiNonlin μ p w t z) (r * θ) :=
      intervalIntegral.integral_congr fun _ _ ↦ by dsimp [H]; rw [deriv_mul_nonlinOp, mul_comm]
    change psiNonlin μ p w t r / r = ∫ θ in (0 : ℝ)..1, H ((t, r), θ)
    rw [hcongr, ← hcomp]; field_simp [hr]

/-- Finite speed of propagation for `T w`: `(T w)(t, r) = 0` for `t ≥ 1`, `t < |r|`, and `p > 0`.
-/
theorem nonlinOp_eq_zero_of_cone {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 0 < p)
    (w : WeightedRadialSpace κ) {t r : ℝ} (ht : 1 ≤ t) (hr : t < |r|) :
    nonlinOp μ p w t r = 0 := by
  have hr0 : r ≠ 0 := fun h ↦ by subst h; rw [abs_zero] at hr; linarith
  rw [nonlinOp_of_ne_zero μ p w t hr0, psiNonlin_def]
  have hs_zero : ∀ s ∈ Set.uIcc (1 : ℝ) t, (∫ ρ in (r - (t - s))..(r + (t - s)),
      epdKernel (liouvilleLambda μ) t s (r - ρ) * nonlinearSource μ p w s ρ) = 0 := fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs
    rw [intervalIntegral.integral_congr fun ρ hρ ↦ ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (by linarith [hs.2])] at hρ
    have hρs : s ≤ |ρ| := by
      rcases lt_abs.mp hr with hrp | hrn
      · exact le_abs.mpr (Or.inl (by linarith [hρ.1]))
      · exact le_abs.mpr (Or.inr (by linarith [hρ.2]))
    rw [nonlinearSource_eq_zero_of_cone μ hp w hs.1 hρs, mul_zero]
  rw [intervalIntegral.integral_congr hs_zero, intervalIntegral.integral_zero, mul_zero, zero_div]

private lemma psiNonlin_sub_eq {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (w v : WeightedRadialSpace κ) {t : ℝ} (ht : 1 ≤ t) (y : ℝ) :
    psiNonlin μ p w t y - psiNonlin μ p v t y =
      epdConst (liouvilleLambda μ) * ∫ s in (1 : ℝ)..t, ∫ ρ in (y - (t - s))..(y + (t - s)),
        epdKernel (liouvilleLambda μ) t s (y - ρ) *
          (nonlinearSource μ p w s ρ - nonlinearSource μ p v s ρ) := by
  let lam := liouvilleLambda μ
  obtain ⟨hK_c, _⟩ := epdKernel_contOn_triple lam
  have hGw := nonlinearSource_continuousOn μ hp w; have hGv := nonlinearSource_continuousOn μ hp v
  have hin : ∀ s ∈ Set.uIcc (1 : ℝ) t, (∫ ρ in (y - (t - s))..(y + (t - s)),
      epdKernel lam t s (y - ρ) * (nonlinearSource μ p w s ρ - nonlinearSource μ p v s ρ)) =
      (∫ ρ in (y - (t - s))..(y + (t - s)), epdKernel lam t s (y - ρ) * nonlinearSource μ p w s ρ) -
        ∫ ρ in (y - (t - s))..(y + (t - s)),
          epdKernel lam t s (y - ρ) * nonlinearSource μ p v s ρ := fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs
    have hi : ∀ H : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry H) (Set.Ici (1 : ℝ) ×ˢ Set.univ) →
        IntervalIntegrable (fun ρ ↦ epdKernel lam t s (y - ρ) * H s ρ) volume
          (y - (t - s)) (y + (t - s)) := fun H hH ↦ by
      let gK : ℝ → ℝ × (ℝ × ℝ) := fun ρ ↦ (t, (s, y - ρ))
      let gH : ℝ → ℝ × ℝ := fun ρ ↦ (s, ρ)
      have hgK : Continuous gK := by dsimp [gK]; fun_prop
      have hgH : Continuous gH := by dsimp [gH]; fun_prop
      have hle : y - (t - s) ≤ y + (t - s) := by linarith [hs.2]
      exact (Set.uIcc_of_le hle ▸
        ((hK_c.comp hgK.continuousOn (s := Set.Icc (y - (t - s)) (y + (t - s))) fun ρ hρ ↦ by
          dsimp only [gK]
          have hsq : (y - ρ) ^ 2 ≤ (t - s) ^ 2 := by
            rw [← sq_abs (y - ρ)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_le.mpr ⟨by linarith [hρ.2], by linarith [hρ.1]⟩) 2
          exact ⟨by linarith, by linarith [hs.1], by
            change (y - ρ) ^ 2 < t ^ 2 + s ^ 2; nlinarith [hs.1]⟩).mul
          (hH.comp hgH.continuousOn (s := Set.Icc (y - (t - s)) (y + (t - s)))
            fun _ _ ↦ ⟨hs.1, trivial⟩))).intervalIntegrable
    simp_rw [mul_sub]; exact intervalIntegral.integral_sub (hi _ hGw) (hi _ hGv)
  have hs_i : ∀ H : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry H) (Set.Ici (1 : ℝ) ×ˢ Set.univ) →
      IntervalIntegrable (fun s ↦ ∫ ρ in (y - (t - s))..(y + (t - s)),
        epdKernel lam t s (y - ρ) * H s ρ) volume 1 t := fun H hH ↦
    (Set.uIcc_of_le ht ▸ ((inner_conv_continuousOn (epdKernel lam) hK_c hH).comp
      (by fun_prop : Continuous fun s : ℝ ↦ (t, (y, s))).continuousOn
      (s := Set.Icc (1 : ℝ) t) fun _ hs ↦ ⟨ht, hs.1, hs.2⟩)).intervalIntegrable
  rw [psiNonlin_def, psiNonlin_def, intervalIntegral.integral_congr hin,
    intervalIntegral.integral_sub (hs_i _ hGw) (hs_i _ hGv)]; ring

/-- Folded nonlinear integral representation for `c_λ⁻¹ r (T w)(t, r)` on `1 ≤ t`, `0 ≤ r ≤ t`. -/
theorem nonlinear_representation_formula {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (w : WeightedRadialSpace κ) {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    (epdConst (liouvilleLambda μ))⁻¹ * (r * nonlinOp μ p w t r) =
      (∫ s in (1 : ℝ)..t, ∫ q in |t - s - r|..(t - s + r),
        epdKernel (liouvilleLambda μ) t s (r - q) * nonlinearSource μ p w s q) +
      ∫ s in (1 : ℝ)..max 1 (t - r), ∫ q in (0 : ℝ)..(t - s - r),
        (epdKernel (liouvilleLambda μ) t s (r - q) -
          epdKernel (liouvilleLambda μ) t s (r + q)) * nonlinearSource μ p w s q := by
  rw [mul_nonlinOp_eq_psiNonlin, psiNonlin_def, ← mul_assoc,
    inv_mul_cancel₀ (epdConst_pos _).ne', one_mul]
  exact inhom_odd_representation μ (nonlinearSource_continuousOn μ hp w)
    (nonlinearSource_neg μ p w) ht hr0 hrt

/-- Folded radial-derivative representation for `c_λ⁻¹ ∂_r(r (T w))(t, r)` on `1 ≤ t`,
`0 ≤ r ≤ t`. -/
theorem nonlinear_deriv_representation_formula {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (w : WeightedRadialSpace κ) {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    (epdConst (liouvilleLambda μ))⁻¹ * deriv (fun y ↦ y * nonlinOp μ p w t y) r =
      (4 : ℝ) ^ (liouvilleLambda μ) *
        (∫ s in (1 : ℝ)..t,
          (nonlinearSource μ p w s (t - s + r) + nonlinearSource μ p w s (t - s - r))) +
      (∫ s in (1 : ℝ)..t, ∫ q in |t - s - r|..(t - s + r),
        deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - q) *
          nonlinearSource μ p w s q) +
      ∫ s in (1 : ℝ)..max 1 (t - r), ∫ q in (0 : ℝ)..(t - s - r),
        (deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - q) -
          deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r + q)) *
          nonlinearSource μ p w s q := by
  have hd := ((inhom_odd_deriv_representation μ (nonlinearSource_continuousOn μ hp w)
    (nonlinearSource_neg μ p w) ht hr0 hrt).const_mul
    (epdConst (liouvilleLambda μ))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ psiNonlin_def μ p w t y)
  rw [deriv_mul_nonlinOp, hd.deriv, ← mul_assoc, inv_mul_cancel₀ (epdConst_pos _).ne', one_mul]

/-- Folded nonlinear difference representation for `c_λ⁻¹ r ((T w)(t, r) - (T v)(t, r))` on
`1 ≤ t`, `0 ≤ r ≤ t`. -/
theorem nonlinear_sub_representation_formula {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (w v : WeightedRadialSpace κ) {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    (epdConst (liouvilleLambda μ))⁻¹ * (r * (nonlinOp μ p w t r - nonlinOp μ p v t r)) =
      (∫ s in (1 : ℝ)..t, ∫ q in |t - s - r|..(t - s + r),
        epdKernel (liouvilleLambda μ) t s (r - q) *
          (nonlinearSource μ p w s q - nonlinearSource μ p v s q)) +
      ∫ s in (1 : ℝ)..max 1 (t - r), ∫ q in (0 : ℝ)..(t - s - r),
        (epdKernel (liouvilleLambda μ) t s (r - q) -
          epdKernel (liouvilleLambda μ) t s (r + q)) *
          (nonlinearSource μ p w s q - nonlinearSource μ p v s q) := by
  rw [mul_sub, mul_nonlinOp_eq_psiNonlin, mul_nonlinOp_eq_psiNonlin,
    psiNonlin_sub_eq μ hp w v ht r, ← mul_assoc, inv_mul_cancel₀ (epdConst_pos _).ne', one_mul]
  have hG_sub : ContinuousOn
      (Function.uncurry fun s ρ ↦ nonlinearSource μ p w s ρ - nonlinearSource μ p v s ρ)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    ((nonlinearSource_continuousOn μ hp w).sub (nonlinearSource_continuousOn μ hp v)).congr
      fun _ _ ↦ rfl
  exact inhom_odd_representation μ hG_sub (fun s ρ ↦ by simp [nonlinearSource_neg]; ring)
    ht hr0 hrt

/-- Folded radial-derivative difference representation for
`c_λ⁻¹ ∂_r(r (T w - T v))(t, r)` on `1 ≤ t`, `0 ≤ r ≤ t`. -/
theorem nonlinear_sub_deriv_representation_formula {κ : ℝ} (μ : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (w v : WeightedRadialSpace κ) {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    (epdConst (liouvilleLambda μ))⁻¹ *
      deriv (fun y ↦ y * (nonlinOp μ p w t y - nonlinOp μ p v t y)) r =
      (4 : ℝ) ^ (liouvilleLambda μ) *
        (∫ s in (1 : ℝ)..t,
          ((nonlinearSource μ p w s (t - s + r) - nonlinearSource μ p v s (t - s + r)) +
            (nonlinearSource μ p w s (t - s - r) - nonlinearSource μ p v s (t - s - r)))) +
      (∫ s in (1 : ℝ)..t, ∫ q in |t - s - r|..(t - s + r),
        deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - q) *
          (nonlinearSource μ p w s q - nonlinearSource μ p v s q)) +
      ∫ s in (1 : ℝ)..max 1 (t - r), ∫ q in (0 : ℝ)..(t - s - r),
        (deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - q) -
          deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r + q)) *
          (nonlinearSource μ p w s q - nonlinearSource μ p v s q) := by
  have hG_sub : ContinuousOn
      (Function.uncurry fun s ρ ↦ nonlinearSource μ p w s ρ - nonlinearSource μ p v s ρ)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    ((nonlinearSource_continuousOn μ hp w).sub (nonlinearSource_continuousOn μ hp v)).congr
      fun _ _ ↦ rfl
  have hd : HasDerivAt (fun y ↦ y * (nonlinOp μ p w t y - nonlinOp μ p v t y)) _ r :=
    ((inhom_odd_deriv_representation μ hG_sub
      (fun s ρ ↦ by simp [nonlinearSource_neg]; ring) ht hr0 hrt).const_mul
      (epdConst (liouvilleLambda μ))).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp only
        rw [mul_sub, mul_nonlinOp_eq_psiNonlin, mul_nonlinOp_eq_psiNonlin,
          psiNonlin_sub_eq μ hp w v ht y])
  rw [hd.deriv, ← mul_assoc, inv_mul_cancel₀ (epdConst_pos _).ne', one_mul]

end NonlinearRepresentation

/-! ### 2. Characteristic Kernel Estimates (§4, Lemma 4.2) -/

section CharacteristicKernelBounds

private lemma epdQ_rpow_le {Q X Y lam : ℝ} (hlam : 0 ≤ lam) (hQ0 : 0 ≤ Q) (hX : 0 < X)
    (hY : 0 < Y) (hQ : Q ≤ 2 * (X / Y)) :
    Q ^ lam ≤ (2 : ℝ) ^ lam * X ^ lam * Y ^ (-lam) := calc
  Q ^ lam ≤ (2 * (X / Y)) ^ lam := Real.rpow_le_rpow hQ0 hQ hlam
  _ = (2 : ℝ) ^ lam * X ^ lam * Y ^ (-lam) := by
      rw [Real.mul_rpow zero_le_two (by positivity), Real.div_rpow hX.le hY.le,
        div_eq_mul_inv, ← Real.rpow_neg hY.le, mul_assoc]

/-- Outer characteristic kernel and derivative bounds on `|t - s - r| ≤ q ≤ t - s + r` with
`0 ≤ q ≤ s`, `1 ≤ s ≤ t`, `0 ≤ r ≤ t`, and `0 < λ < 1 / 2`. -/
theorem characteristic_kernel_outer_bounds {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    ∃ C > 0, ∀ t r s q : ℝ, 1 ≤ t → 0 ≤ r → r ≤ t → 1 ≤ s → s ≤ t → 0 ≤ q → q ≤ s →
      |t - s - r| ≤ q → q ≤ t - s + r →
      |epdKernel lam t s (r - q)| ≤ C * (s + q) ^ lam * ((s + q) - (q - s)) ^ (-lam) ∧
        |deriv (fun y ↦ epdKernel lam t s y) (r - q)| ≤
          C * (s + q) ^ (lam - 1) * ((s + q) - (q - s)) ^ (-lam) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := epdKernel_bound hlam0 hlam1
  obtain ⟨C₂, hC₂, hb₂⟩ := epdKernel_deriv_bound hlam0 hlam1
  let C : ℝ := max C₁ C₂ * (2 : ℝ) ^ lam
  refine ⟨C, by positivity, fun t r s q ht hr0 hrt hs1 hst hq0 hqs hq_lo hq_hi ↦ ?_⟩
  let ξ : ℝ := s + q; let η : ℝ := q - s; let A₀ : ℝ := t + r; let B₀ : ℝ := t - r
  have ht0 : 0 < t := by linarith
  have hξ_pos : 0 < ξ := by dsimp [ξ]; linarith
  have hξη_pos : 0 < ξ - η := by dsimp [ξ, η]; linarith
  have hlo := abs_le.mp hq_lo
  have hy_le : |r - q| ≤ t - s := abs_le.mpr ⟨by linarith, by linarith [hlo.1]⟩
  have hD_eq : epdD t s (r - q) = (B₀ + ξ) * (A₀ - η) := by
    rw [epdD_def]; dsimp [A₀, B₀, ξ, η]; ring
  have hAη_lo : ξ ≤ A₀ - η := by dsimp [A₀, ξ, η]; linarith
  have hD_pos : 0 < epdD t s (r - q) := by rw [hD_eq]; dsimp [B₀]; nlinarith
  have hQ_hi : epdQ t s (r - q) ≤ 2 * (ξ / (ξ - η)) := by
    rw [epdQ_def, hD_eq, show 4 * t * s = 2 * t * (ξ - η) by dsimp [ξ, η]; ring,
      div_le_iff₀ (by positivity)]
    have hprod : (B₀ + ξ) * (A₀ - η) ≤ (2 * ξ) * (2 * t) :=
      mul_le_mul (by dsimp [B₀, ξ]; linarith [hlo.2]) (by dsimp [A₀, η]; linarith [hlo.1])
        (by linarith) (by linarith)
    calc (B₀ + ξ) * (A₀ - η) ≤ 4 * t * ξ := by linarith
      _ = 2 * (ξ / (ξ - η)) * (2 * t * (ξ - η)) := by field_simp [hξη_pos.ne']; ring
  have hQ_pow := epdQ_rpow_le hlam0.le (by rw [epdQ_def]; positivity) hξ_pos hξη_pos hQ_hi
  have hyD : |r - q| / epdD t s (r - q) ≤ ξ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, div_le_iff₀ hD_pos, le_inv_mul_iff₀ hξ_pos, hD_eq]
    rcases le_or_gt 0 (r - q) with hrq | hrq
    · rw [abs_of_nonneg hrq]
      exact mul_le_mul (by dsimp [B₀]; linarith) (by dsimp [A₀, η]; linarith) hrq
        (by dsimp [B₀]; linarith)
    · rw [abs_of_neg hrq, mul_comm (B₀ + ξ)]
      exact mul_le_mul hAη_lo (by dsimp [B₀, ξ]; linarith) (by linarith) (by linarith)
  have hQ_nn : 0 ≤ epdQ t s (r - q) := by rw [epdQ_def]; positivity
  refine ⟨(hb₁ t s (r - q) hs1 hst hy_le).trans
      ((mul_le_mul (le_max_left C₁ C₂) hQ_pow (Real.rpow_nonneg hQ_nn _)
        (by positivity)).trans_eq (by dsimp [C]; ring)), ?_⟩
  have hξ_add : ξ ^ lam * ξ ^ (-1 : ℝ) = ξ ^ (lam - 1) := by
    rw [← Real.rpow_add hξ_pos]; congr 1
  exact (hb₂ t s (r - q) hs1 hst hy_le).trans
    ((mul_le_mul (mul_le_mul (le_max_right C₁ C₂) hQ_pow (Real.rpow_nonneg hQ_nn _)
      (by positivity)) hyD (by positivity) (by positivity)).trans_eq
      (by rw [show max C₁ C₂ * ((2 : ℝ) ^ lam * ξ ^ lam * (ξ - η) ^ (-lam)) * ξ ^ (-1 : ℝ) =
        C * (ξ ^ lam * ξ ^ (-1 : ℝ)) * (ξ - η) ^ (-lam) by dsimp [C]; ring, hξ_add]))

/-- Inner characteristic kernel cancellation and derivative bounds on `1 ≤ s ≤ t - r` and
`0 ≤ q ≤ min s (t - s - r)` for `r ≥ 0` and `0 < λ < 1 / 2`. -/
theorem characteristic_kernel_inner_bounds {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    ∃ C > 0, ∀ t r s q : ℝ, 0 ≤ r → 1 ≤ s → s ≤ t - r → 0 ≤ q → q ≤ min s (t - s - r) →
      |epdKernel lam t s (r - q) - epdKernel lam t s (r + q)| ≤
        C * (r * q * (t - r) ^ lam / ((t + r) * ((t - r) - (q - s)))) *
          ((s + q) - (q - s)) ^ (-lam) ∧
      |deriv (fun y ↦ epdKernel lam t s y) (r - q)| +
        |deriv (fun y ↦ epdKernel lam t s y) (r + q)| ≤
        C * ((r + q) * (t - r) ^ lam / ((t + r) * ((t - r) - (q - s)))) *
          ((s + q) - (q - s)) ^ (-lam) := by
  obtain ⟨C₂, hC₂, hb₂⟩ := epdKernel_deriv_bound hlam0 hlam1
  let C : ℝ := 4 * C₂ * (2 : ℝ) ^ lam
  refine ⟨C, by positivity, fun t r s q hr0 hs1 hstr hq0 hq_min ↦ ?_⟩
  let A₀ : ℝ := t + r; let B₀ : ℝ := t - r; let ξ : ℝ := s + q; let η : ℝ := q - s
  have hqs : q ≤ s := hq_min.trans (min_le_left _ _)
  have hqtsr : q ≤ t - s - r := hq_min.trans (min_le_right _ _)
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hA₀_pos : 0 < A₀ := by dsimp [A₀]; linarith
  have hB₀_pos : 0 < B₀ := by dsimp [B₀]; linarith
  have hξη_pos : 0 < ξ - η := by dsimp [ξ, η]; linarith
  have hBη_pos : 0 < B₀ - η := by dsimp [B₀, η]; linarith
  have habs_le : |r - q| ≤ r + q := abs_le.mpr ⟨by linarith, by linarith⟩
  let M : ℝ := C₂ * (2 : ℝ) ^ lam * ((r + q) * B₀ ^ lam / (A₀ * (B₀ - η))) * (ξ - η) ^ (-lam)
  have hderiv_bd : ∀ y ∈ Set.Icc |r - q| (r + q),
      |deriv (fun z ↦ epdKernel lam t s z) y| ≤ M := fun y hy ↦ by
    have hy0 : 0 ≤ y := (abs_nonneg _).trans hy.1
    have hysq_lo : (r - q) ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs (r - q)]; exact pow_le_pow_left₀ (abs_nonneg _) hy.1 2
    have hD_lo : A₀ * (B₀ - η) ≤ epdD t s y := by
      have heq : (t + s) ^ 2 - (r + q) ^ 2 = (A₀ + ξ) * (B₀ - η) := by dsimp [A₀, B₀, ξ, η]; ring
      rw [epdD_def]; dsimp [ξ] at heq; nlinarith [pow_le_pow_left₀ hy0 hy.2 2]
    have hD_pos : 0 < epdD t s y := lt_of_lt_of_le (by positivity) hD_lo
    have hQ_hi : epdQ t s y ≤ 2 * (B₀ / (ξ - η)) := by
      have heq : (t + s) ^ 2 - (r - q) ^ 2 = (B₀ + ξ) * (A₀ - η) := by dsimp [A₀, B₀, ξ, η]; ring
      have hprod : (B₀ + ξ) * (A₀ - η) ≤ (2 * B₀) * (2 * t) :=
        mul_le_mul (by dsimp [B₀, ξ]; linarith) (by dsimp [A₀, η]; linarith)
          (by dsimp [A₀, η]; linarith) (by positivity)
      rw [epdQ_def, show 4 * t * s = 2 * t * (ξ - η) by dsimp [ξ, η]; ring,
        div_le_iff₀ (by positivity)]
      calc epdD t s y ≤ 4 * t * B₀ := by rw [epdD_def]; linarith
        _ = 2 * (B₀ / (ξ - η)) * (2 * t * (ξ - η)) := by field_simp [hξη_pos.ne']; ring
    have hQ_pow := epdQ_rpow_le hlam0.le (by rw [epdQ_def]; positivity) hB₀_pos hξη_pos hQ_hi
    have hyD : |y| / epdD t s y ≤ (r + q) / (A₀ * (B₀ - η)) := by
      rw [abs_of_nonneg hy0]; exact div_le_div₀ (by positivity) hy.2 (by positivity) hD_lo
    exact (hb₂ t s y hs1 (by linarith) (by rw [abs_of_nonneg hy0]; linarith [hy.2])).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hQ_pow hC₂.le) hyD
        (by positivity) (by positivity)).trans_eq (by dsimp [M]; ring))
  have hd_rq : |deriv (fun y ↦ epdKernel lam t s y) (r - q)| ≤ M := by
    have heq : |deriv (fun y ↦ epdKernel lam t s y) (r - q)| =
        |deriv (fun y ↦ epdKernel lam t s y) (|r - q|)| := by
      rcases le_or_gt 0 (r - q) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, deriv_epdKernel_neg, abs_neg]
    rw [heq]; exact hderiv_bd |r - q| ⟨le_rfl, habs_le⟩
  refine ⟨?_, ?_⟩
  · have hysq : ∀ y ∈ Set.uIcc |r - q| (r + q), y ^ 2 < t ^ 2 + s ^ 2 := fun y hy ↦ by
      rw [Set.uIcc_of_le habs_le] at hy
      nlinarith [pow_le_pow_left₀ ((abs_nonneg _).trans hy.1) (by linarith [hy.2] : y ≤ t - s) 2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ (epdKernel_deriv_eq_on_cone lam ht0 hs0 (hysq y hy)).congr_deriv
        (epdKernel_deriv_eq_on_cone lam ht0 hs0 (hysq y hy)).deriv.symm)
      (((epdKernel_contOn_triple lam).2.comp
        (by fun_prop : Continuous fun y : ℝ ↦ (t, (s, y))).continuousOn
        (s := Set.uIcc |r - q| (r + q)) fun y hy ↦ ⟨ht0, hs0, hysq y hy⟩).intervalIntegrable)
    have hk_abs : epdKernel lam t s |r - q| = epdKernel lam t s (r - q) := by
      rcases le_or_gt 0 (r - q) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, epdKernel_neg]
    rw [hk_abs] at hftc
    have hint_le : |epdKernel lam t s (r + q) - epdKernel lam t s (r - q)| ≤
        M * |(r + q) - (|r - q|)| := by
      rw [← hftc]
      have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := |r - q|) (b := r + q) (f := fun y ↦ deriv (fun z ↦ epdKernel lam t s z) y)
        (C := M) fun y hy ↦ by
          rw [Real.norm_eq_abs]; exact hderiv_bd y (Set.uIcc_of_le habs_le ▸ uIoc_subset_uIcc hy)
      rwa [Real.norm_eq_abs] at hint_norm
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr habs_le)] at hint_le
    have hprod_rq : (r + q) * (r + q - |r - q|) ≤ 4 * r * q := by
      rcases le_or_gt r q with hrq | hrq
      · rw [abs_of_nonpos (by linarith)]; nlinarith
      · rw [abs_of_pos (by linarith)]; nlinarith
    calc |epdKernel lam t s (r - q) - epdKernel lam t s (r + q)|
        ≤ C₂ * (2 : ℝ) ^ lam * ((r + q) * (r + q - |r - q|)) *
            (B₀ ^ lam / (A₀ * (B₀ - η)) * (ξ - η) ^ (-lam)) :=
          hint_le.trans_eq (by dsimp [M]; ring)
      _ ≤ C₂ * (2 : ℝ) ^ lam * (4 * r * q) *
            (B₀ ^ lam / (A₀ * (B₀ - η)) * (ξ - η) ^ (-lam)) := by gcongr
      _ = C * (r * q * B₀ ^ lam / (A₀ * (B₀ - η))) * (ξ - η) ^ (-lam) := by dsimp [C]; ring
  · have hM0 : 0 ≤ C₂ * (2 : ℝ) ^ lam * ((r + q) * B₀ ^ lam / (A₀ * (B₀ - η))) *
        (ξ - η) ^ (-lam) := by positivity
    have hd_rpq := hderiv_bd (r + q) ⟨habs_le, le_rfl⟩
    dsimp [C, M] at hd_rq hd_rpq ⊢; linarith

/-- Inner characteristic kernel derivative-difference bound on `1 ≤ s ≤ t - r` and
`0 ≤ q ≤ min s (t - s - r)` for `r ≥ 0` and `0 < λ < 1 / 2`. -/
theorem characteristic_kernel_inner_deriv_sub_bound {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1 / 2) :
    ∃ C > 0, ∀ t r s q : ℝ, 0 ≤ r → 1 ≤ s → s ≤ t - r → 0 ≤ q → q ≤ min s (t - s - r) →
      |deriv (fun y ↦ epdKernel lam t s y) (r - q) -
        deriv (fun y ↦ epdKernel lam t s y) (r + q)| ≤
        C * ((r + q) * (t - r) ^ lam / ((t + r) * ((t - r) - (q - s)))) *
          ((s + q) - (q - s)) ^ (-lam) := by
  obtain ⟨C, hC, hb⟩ := characteristic_kernel_inner_bounds hlam0 hlam1
  exact ⟨C, hC, fun t r s q hr0 hs1 hstr hq0 hq_min ↦
    (abs_sub _ _).trans (hb t r s q hr0 hs1 hstr hq0 hq_min).2⟩

end CharacteristicKernelBounds

/-! ### 3. Characteristic Integral Estimate (§4, Lemma 4.3) -/

section CharacteristicIntegral

/-- Characteristic power-weight integral
`I_j(ξ) = ∫_{-ξ}^0 (ξ + η)^j (ξ - η)^(-β - λ) (1 - η)^(-p(κ - 1)) dη`. -/
def charIntegral (μ p κ : ℝ) (j : ℕ) (ξ : ℝ) : ℝ :=
  ∫ η in (-ξ)..0,
    (ξ + η) ^ j * (ξ - η) ^ (-nonlinearBeta μ p - liouvilleLambda μ) *
      (1 - η) ^ (-p * (κ - 1))

theorem charIntegral_def (μ p κ : ℝ) (j : ℕ) (ξ : ℝ) :
    charIntegral μ p κ j ξ =
      ∫ η in (-ξ)..0,
        (ξ + η) ^ j * (ξ - η) ^ (-nonlinearBeta μ p - liouvilleLambda μ) *
          (1 - η) ^ (-p * (κ - 1)) := by rfl

private lemma rpow_le_const_mul_one_add_rpow {a b ξ : ℝ} (hab : a ≤ b) (hξ : 1 ≤ ξ) :
    ξ ^ a ≤ max 1 ((2 : ℝ) ^ (-a)) * (1 + ξ) ^ b := by
  have hξ0 : 0 < ξ := by linarith
  have hstep1 : ξ ^ a ≤ max 1 ((2 : ℝ) ^ (-a)) * (1 + ξ) ^ a := by
    rcases le_or_gt 0 a with ha | ha
    · exact (Real.rpow_le_rpow hξ0.le (by linarith) ha).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · have h2ξ : (1 + ξ) ^ (-a) ≤ (2 : ℝ) ^ (-a) * ξ ^ (-a) := by
        rw [← Real.mul_rpow zero_le_two hξ0.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      have hp1 : 0 < ξ ^ (-a) := Real.rpow_pos_of_pos hξ0 _
      have hp2 : 0 < (1 + ξ) ^ (-a) := Real.rpow_pos_of_pos (by linarith) _
      have hinv : ξ ^ a ≤ (2 : ℝ) ^ (-a) * (1 + ξ) ^ a := by
        rw [show ξ ^ a = (ξ ^ (-a))⁻¹ by rw [Real.rpow_neg hξ0.le, inv_inv],
          show (1 + ξ) ^ a = ((1 + ξ) ^ (-a))⁻¹ by rw [Real.rpow_neg (by linarith), inv_inv],
          inv_le_iff_one_le_mul₀' hp1]
        calc (1 : ℝ) ≤ (2 : ℝ) ^ (-a) * ξ ^ (-a) / (1 + ξ) ^ (-a) := (one_le_div hp2).mpr h2ξ
          _ = ξ ^ (-a) * ((2 : ℝ) ^ (-a) * ((1 + ξ) ^ (-a))⁻¹) := by ring
      exact hinv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact hstep1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hab) (by positivity))

private lemma integral_one_sub_rpow_half {m ξ : ℝ} (hξ : 1 ≤ ξ) :
    (∫ η in (-ξ / 2)..0, (1 - η) ^ (-m)) =
      if m = 1 then Real.log (1 + ξ / 2)
      else ((1 + ξ / 2) ^ (1 - m) - 1) / (1 - m) := by
  have h1pos : ∀ η ∈ Set.uIcc (-ξ / 2) 0, 0 < 1 - η := fun η hη ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hη; linarith [hη.2]
  have hint : IntervalIntegrable (fun η : ℝ ↦ (1 - η) ^ (-m)) volume (-ξ / 2) 0 :=
    ((by fun_prop : Continuous fun η : ℝ ↦ 1 - η).continuousOn.rpow_const
      fun η hη ↦ Or.inl (h1pos η hη).ne').intervalIntegrable
  split_ifs with hm
  · subst hm
    have hd : ∀ η ∈ Set.uIcc (-ξ / 2) 0,
        HasDerivAt (fun x ↦ -Real.log (1 - x)) ((1 - η) ^ (-(1 : ℝ))) η := fun η hη ↦
      (((Real.hasDerivAt_log (h1pos η hη).ne').comp η
        ((hasDerivAt_const η (1 : ℝ)).sub (hasDerivAt_id' η))).neg).congr_deriv
        (by rw [Real.rpow_neg_one]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_zero, Real.log_one,
      neg_zero, zero_sub, neg_neg, show 1 - -ξ / 2 = 1 + ξ / 2 by ring]
  · have h1m : 1 - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
    have hd : ∀ η ∈ Set.uIcc (-ξ / 2) 0,
        HasDerivAt (fun x ↦ -(1 - x) ^ (1 - m) / (1 - m)) ((1 - η) ^ (-m)) η := fun η hη ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) η :=
        ((hasDerivAt_id' η).const_sub (1 : ℝ)).congr_deriv (by ring)
      refine ((hsub.rpow_const (p := 1 - m)
        (Or.inl (h1pos η hη).ne')).neg.div_const (1 - m)).congr_deriv ?_
      rw [show 1 - m - 1 = -m by ring]; field_simp [h1m]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_zero, Real.one_rpow,
      show 1 - -ξ / 2 = 1 + ξ / 2 by ring]; field_simp [h1m]; ring

/-- Characteristic integral bound `I_j(ξ) ≤ C (1 + ξ)^(p + j - 1 - κ - λ)` for `ξ ≥ 1`, any
`j : ℕ`, and admissible `κ` in the critical regime `14 / 5 ≤ μ < 3`, `5 / 3 < p ≤ 1 + 2 / μ`. -/
theorem characteristic_integral_bound {μ p κ : ℝ} (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3)
    (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ) (hκ : IsAdmissibleKappa μ p κ) (j : ℕ) :
    ∃ C > 0, ∀ ξ : ℝ, 1 ≤ ξ →
      charIntegral μ p κ j ξ ≤ C * (1 + ξ) ^ (p + (j : ℝ) - 1 - κ - liouvilleLambda μ) := by
  let β := nonlinearBeta μ p; let lam := liouvilleLambda μ; let m := p * (κ - 1)
  let E := p + (j : ℝ) - 1 - κ - lam; let a₁ := (j : ℝ) + 1 - m - β - lam
  let a₂ := (j : ℝ) - β - lam; let δ := p + β - 1 - κ
  have hβ := nonlinearBeta_mem_Ioc hμ_lo hp_lo hp_hi
  have hlam := liouvilleLambda_mem_Ico hμ_lo hμ_hi
  obtain ⟨hκ_lo, hκ_hi⟩ := (isAdmissibleKappa_def μ p κ).mp hκ
  have hp1 : 0 < p - 1 := by linarith
  have hκ1 : 1 < κ := (one_lt_two_sub_beta_div hμ_lo hμ_hi hp_lo hp_hi).trans hκ_lo
  have hm_pos : 0 < m := mul_pos (by linarith) (by linarith)
  have h2β : 2 - β < (p - 1) * κ := by rwa [div_lt_iff₀ hp1, mul_comm] at hκ_lo
  have hδ_pos : 0 < δ := by have := hκ_hi.trans_le (min_le_left _ _); dsimp [δ]; linarith
  have ha₁_le : a₁ ≤ E := by have : 0 < E - a₁ := by dsimp [E, a₁, m]; linarith
                             linarith
  have ha₂_le : a₂ ≤ E := by have : 0 < E - a₂ := by dsimp [E, a₂]; linarith
                             linarith
  let K₁ : ℝ := max 1 ((2 : ℝ) ^ (-a₁)); let K₂ : ℝ := max 1 ((2 : ℝ) ^ (-a₂))
  let C_mid : ℝ := if m = 1 then δ⁻¹ * K₂
    else if m < 1 then (2 : ℝ) ^ (1 - m) / (1 - m) * K₁ else (m - 1)⁻¹ * K₂
  have hC_mid_pos : 0 < C_mid := by
    dsimp only [C_mid]; split_ifs with hm1 hmlt
    · positivity
    · have : 0 < 1 - m := by linarith
      positivity
    · have : 0 < m - 1 := by linarith [lt_of_le_of_ne (not_lt.mp hmlt) (Ne.symm hm1)]
      positivity
  refine ⟨(2 : ℝ) ^ m * K₁ + C_mid, by positivity, fun ξ hξ ↦ ?_⟩
  have hξ0 : 0 < ξ := by linarith
  let f : ℝ → ℝ := fun η ↦ (ξ + η) ^ j * (ξ - η) ^ (-β - lam) * (1 - η) ^ (-m)
  have hf_cont : ContinuousOn f (Set.Icc (-ξ) 0) :=
    (((by fun_prop : Continuous fun η : ℝ ↦ (ξ + η) ^ j).continuousOn).mul
      ((by fun_prop : Continuous fun η : ℝ ↦ ξ - η).continuousOn.rpow_const
        fun _ hη ↦ Or.inl (by linarith [hη.2]))).mul
      ((by fun_prop : Continuous fun η : ℝ ↦ 1 - η).continuousOn.rpow_const
        fun _ hη ↦ Or.inl (by linarith [hη.2]))
  have hint_f : ∀ a b : ℝ, -ξ ≤ a → a ≤ b → b ≤ 0 → IntervalIntegrable f volume a b :=
    fun a b ha hab hb ↦
      (hf_cont.mono (Set.uIcc_of_le hab ▸ Set.Icc_subset_Icc ha hb)).intervalIntegrable
  have hf_base : ∀ η ∈ Set.Icc (-ξ) 0, (ξ + η) ^ j * (ξ - η) ^ (-β - lam) ≤ ξ ^ a₂ :=
    fun η hη ↦ by
      have h1 : (ξ + η) ^ j ≤ ξ ^ (j : ℝ) := by
        rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by linarith [hη.1]) (by linarith [hη.2]) j
      have h2 : (ξ - η) ^ (-β - lam) ≤ ξ ^ (-β - lam) :=
        Real.rpow_le_rpow_of_nonpos hξ0 (by linarith [hη.2]) (by linarith [hβ.1, hlam.1])
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith [hη.2]) _) (by positivity)).trans_eq
        (by rw [← Real.rpow_add hξ0]; dsimp [a₂]; congr 1; ring)
  rw [charIntegral_def, show -p * (κ - 1) = -m by dsimp [m]; ring]
  change (∫ η in (-ξ)..0, f η) ≤ ((2 : ℝ) ^ m * K₁ + C_mid) * (1 + ξ) ^ E
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_f (-ξ) (-ξ / 2) le_rfl (by linarith) (by linarith))
    (hint_f (-ξ / 2) 0 (by linarith) (by linarith) le_rfl)]
  have hleft : (∫ η in (-ξ)..(-ξ / 2), f η) ≤ (2 : ℝ) ^ m * K₁ * (1 + ξ) ^ E := by
    have hpt : ∀ η ∈ Set.Icc (-ξ) (-ξ / 2), f η ≤ (2 : ℝ) ^ m * ξ ^ (a₂ - m) := fun η hη ↦ by
      have h3 : (1 - η) ^ (-m) ≤ (2 : ℝ) ^ m * ξ ^ (-m) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hη.2] : ξ / 2 ≤ 1 - η)
          (by linarith)).trans_eq (by
          rw [div_eq_mul_inv, Real.mul_rpow hξ0.le (by positivity), Real.inv_rpow zero_le_two,
            Real.rpow_neg zero_le_two, inv_inv, mul_comm])
      exact (mul_le_mul (hf_base η ⟨hη.1, by linarith [hη.2]⟩) h3
        (Real.rpow_nonneg (by linarith [hη.2]) _) (by positivity)).trans_eq
        (by rw [mul_left_comm, ← Real.rpow_add hξ0, ← sub_eq_add_neg])
    have hint_c := intervalIntegral.integral_mono_on (by linarith : -ξ ≤ -ξ / 2)
      (hint_f (-ξ) (-ξ / 2) le_rfl (by linarith) (by linarith)) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, show -ξ / 2 - -ξ = ξ / 2 by ring] at hint_c
    have hpow : ξ * ξ ^ (a₂ - m) = ξ ^ a₁ := by
      conv_lhs => arg 1; rw [← Real.rpow_one ξ]
      rw [← Real.rpow_add hξ0]; dsimp [a₁, a₂]; congr 1; ring
    have hnn : 0 ≤ (2 : ℝ) ^ m * ξ ^ a₁ := by positivity
    calc (∫ η in (-ξ)..(-ξ / 2), f η)
        ≤ (1 / 2) * ((2 : ℝ) ^ m * (ξ * ξ ^ (a₂ - m))) := by linarith
      _ ≤ (2 : ℝ) ^ m * ξ ^ a₁ := by rw [hpow]; linarith
      _ ≤ (2 : ℝ) ^ m * K₁ * (1 + ξ) ^ E := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (rpow_le_const_mul_one_add_rpow ha₁_le hξ) (by positivity)
  have hright : (∫ η in (-ξ / 2)..0, f η) ≤ C_mid * (1 + ξ) ^ E := by
    have hint_g : IntervalIntegrable (fun η : ℝ ↦ (1 - η) ^ (-m)) volume (-ξ / 2) 0 :=
      ((by fun_prop : Continuous fun η : ℝ ↦ 1 - η).continuousOn.rpow_const fun η hη ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hη
        exact Or.inl (by linarith [hη.2])).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on (by linarith : -ξ / 2 ≤ 0)
      (hint_f (-ξ / 2) 0 (by linarith) (by linarith) le_rfl) (hint_g.const_mul (ξ ^ a₂))
      fun η hη ↦ mul_le_mul_of_nonneg_right (hf_base η ⟨by linarith [hη.1], hη.2⟩)
        (Real.rpow_nonneg (by linarith [hη.2]) _)
    rw [intervalIntegral.integral_const_mul, integral_one_sub_rpow_half hξ] at hmono
    refine hmono.trans ?_; dsimp only [C_mid]; split_ifs with hm1 hmlt
    · have hlog : Real.log (1 + ξ / 2) ≤ δ⁻¹ * (1 + ξ) ^ δ := by
        refine (Real.log_le_log (by positivity) (by linarith : 1 + ξ / 2 ≤ 1 + ξ)).trans ?_
        rw [le_inv_mul_iff₀ hδ_pos, ← Real.log_rpow (by linarith : 0 < 1 + ξ)]
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1 + ξ) δ)]
      calc ξ ^ a₂ * Real.log (1 + ξ / 2)
          ≤ (K₂ * (1 + ξ) ^ a₂) * (δ⁻¹ * (1 + ξ) ^ δ) :=
            mul_le_mul (rpow_le_const_mul_one_add_rpow le_rfl hξ) hlog
              (Real.log_nonneg (by linarith)) (by positivity)
        _ = δ⁻¹ * K₂ * (1 + ξ) ^ E := by
            rw [show (K₂ * (1 + ξ) ^ a₂) * (δ⁻¹ * (1 + ξ) ^ δ) =
              δ⁻¹ * K₂ * ((1 + ξ) ^ a₂ * (1 + ξ) ^ δ) by ring,
              ← Real.rpow_add (by linarith : 0 < 1 + ξ)]; congr 2; dsimp [a₂, δ, E]; ring
    · have h1m : 0 < 1 - m := by linarith
      have h2ξ : ((1 + ξ / 2) ^ (1 - m) - 1) / (1 - m) ≤
          (2 : ℝ) ^ (1 - m) / (1 - m) * ξ ^ (1 - m) := by
        have hle : (1 + ξ / 2) ^ (1 - m) - 1 ≤ (2 : ℝ) ^ (1 - m) * ξ ^ (1 - m) := by
          rw [← Real.mul_rpow zero_le_two hξ0.le]
          linarith [Real.rpow_le_rpow (by positivity) (by linarith : 1 + ξ / 2 ≤ 2 * ξ) h1m.le]
        exact (div_le_div_of_nonneg_right hle h1m.le).trans_eq (by ring)
      calc ξ ^ a₂ * (((1 + ξ / 2) ^ (1 - m) - 1) / (1 - m))
          ≤ (2 : ℝ) ^ (1 - m) / (1 - m) * (ξ ^ a₂ * ξ ^ (1 - m)) :=
            (mul_le_mul_of_nonneg_left h2ξ (by positivity)).trans_eq (by ring)
        _ = (2 : ℝ) ^ (1 - m) / (1 - m) * ξ ^ a₁ := by
            rw [← Real.rpow_add hξ0]; congr 2; dsimp [a₁, a₂]; ring
        _ ≤ (2 : ℝ) ^ (1 - m) / (1 - m) * K₁ * (1 + ξ) ^ E := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (rpow_le_const_mul_one_add_rpow ha₁_le hξ) (by positivity)
    · have hm1_pos : 0 < m - 1 := by linarith [lt_of_le_of_ne (not_lt.mp hmlt) (Ne.symm hm1)]
      have hbd : ((1 + ξ / 2) ^ (1 - m) - 1) / (1 - m) ≤ (m - 1)⁻¹ := by
        rw [show 1 - m = -(m - 1) by ring, div_neg, ← neg_div, neg_sub, ← one_div]
        exact div_le_div_of_nonneg_right
          (sub_le_self 1 (Real.rpow_nonneg (by positivity) _)) hm1_pos.le
      exact ((mul_le_mul_of_nonneg_left hbd (by positivity)).trans
        (mul_le_mul_of_nonneg_right (rpow_le_const_mul_one_add_rpow ha₂_le hξ)
          (by positivity))).trans_eq (by ring)
  linarith

end CharacteristicIntegral

end Papers.arxiv_2608_29258

end
