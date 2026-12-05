module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "The Heavy Chain PDE:
   Rapid Stabilization by Backstepping", arXiv:2609.14947 (v1),
   https://arxiv.org/abs/2609.14947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14947.TargetGenerator
public import Papers.arxiv_2609_14947.WeightedSpaces

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Target PDE Intertwining, Lyapunov Passivity, and Feedback Law

Formalizes the Volterra intertwining calculation, target Lyapunov decay, port passivity, and
boundary feedback law of Section 3.1 (`sec:target`) of the heavy-chain paper:

1. **Coupling tilt and spatial/time intertwining (`eq:tilt`, `eq:identA`, `eq:intermediate`,
   `eq:tgt`)**: proves `tilt_coupling_product`, differentiates moving-boundary Volterra integrals
   via the smooth decomposition `K(x, y) = skFactor(x, y) * √y`, establishes the
   integration-by-parts residual identity \eqref{eq:identA}, and derives both
   `backstepTransformPointwise_spatial_intertwining` (`A (𝒯_λ Φ) = λ (𝒯_λ Φ) + 𝒯_λ (A Φ)`)
   and `backstepTransformPointwise_intertwining` (plant solutions of \eqref{eq:sys} map to
   \eqref{eq:tgt}).
2. **Target Lyapunov decay and block passivity (`eq:tgtdecay`, `fig:blocks`)**: derives the
   boundary port passivity identities for the transport and `σ`-oscillator blocks of Figure 1
   and proves the exact decay identity \eqref{eq:tgtdecay}.
3. **Rapid stabilization feedback law (`eq:omegat1`--`eq:rapidfb`)**: defines
   `rapidFeedbackLaw`, links its distributed integral term to `gainVelTrue` and `gainStrainTrue`
   via `integral_trueGains_eq_rapidfb`, and proves that \eqref{eq:tgtbc} holds if and only if
   `u_x(1) = rapidFeedbackLaw ...`.

## Source correspondence

- `\label{eq:tilt}`, `\label{eq:intermediate}`, `\label{eq:identA}`, `\label{eq:tgt}`:
  `tilt_coupling_product`, `backstepTransformPointwise_identA_Ioc`,
  `backstepTransformPointwise_spatial_intertwining`, `backstepTransformPointwise_intertwining`.
- `\label{fig:blocks}`, `\label{eq:tgtbcode}`, `\label{eq:tgtdecay}`:
  `fig_blocks_passivity`, `tgt_lyapunov_decay`.
- `\label{eq:omegat1}`, `\label{eq:rapidfb}`, `\label{eq:tgtbc}`:
  `targetCompanion_at_two_eq`, `rapidFeedbackLaw`, `rapidFeedbackLaw_eq_integral_gains`,
  `rapidFeedbackLaw_iff_targetBC`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction Interval

namespace Papers.arxiv_2609_14947

/-! ### Section 1: Coupling Tilt, Volterra Differentiation, and PDE Intertwining -/

/-- Coupling-product invariance \eqref{eq:tilt}:
`(e^{-2λ x̂}/(2x̂)) * (-e^{2λ x̂}/(2x̂)) = -1/(4x̂²)`. -/
theorem tilt_coupling_product (lam : ℝ) {xh : ℝ} (hxh : xh ≠ 0) :
    (Real.exp (-2 * lam * xh) / (2 * xh)) * (-(Real.exp (2 * lam * xh) / (2 * xh))) =
      -(1 / (4 * xh ^ 2)) := by
  have hexp : Real.exp (-2 * lam * xh) * Real.exp (2 * lam * xh) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc (Real.exp (-2 * lam * xh) / (2 * xh)) * (-(Real.exp (2 * lam * xh) / (2 * xh)))
      = -(Real.exp (-2 * lam * xh) * Real.exp (2 * lam * xh)) / (4 * xh ^ 2) := by
        field_simp [hxh]; ring
    _ = -(1 / (4 * xh ^ 2)) := by rw [hexp]; ring

private def skFactor (lam : ℝ) (sk : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  x ^ (-(3 / 2 : ℝ)) * sk (lam * x) (y / x)

private def skFactorDerivX (lam : ℝ) (sk : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  -(3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ)) * sk (lam * x) (y / x) +
    x ^ (-(3 / 2 : ℝ)) *
      (lam * fderiv ℝ (Function.uncurry sk) (lam * x, y / x) (1, 0) -
        (y / x ^ 2) * fderiv ℝ (Function.uncurry sk) (lam * x, y / x) (0, 1))

private lemma physKernel_eq_skFactor {lam : ℝ} {sk K : ℝ → ℝ → ℝ}
    (hK : ∀ x y, 0 < x → 0 ≤ y → K x y = √(y / x) / x * sk (lam * x) (y / x))
    {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    K x y = skFactor lam sk x y * √y := by
  rw [hK x y hx hy, skFactor, Real.sqrt_div hy]
  have hrpow : x ^ (-(3 / 2 : ℝ)) = (√x * x)⁻¹ := by
    rw [Real.rpow_neg hx.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
  rw [hrpow]
  field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne']

private lemma kernel_derivX_eq_skFactorDerivX {lam : ℝ} {sk K : ℝ → ℝ → ℝ}
    (hcd : ContDiff ℝ 1 (Function.uncurry sk))
    (hK : ∀ x y, 0 < x → 0 ≤ y → K x y = √(y / x) / x * sk (lam * x) (y / x))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    deriv (fun t ↦ K t y) x = skFactorDerivX lam sk x y * √y := by
  have hsk_fd : ∀ p : ℝ × ℝ, HasFDerivAt (Function.uncurry sk)
      (fderiv ℝ (Function.uncurry sk) p) p := fun p ↦
    ((hcd.differentiable one_ne_zero p).hasFDerivAt)
  have harg : HasDerivAt (fun t : ℝ ↦ (lam * t, y / t)) (lam, -(y / x ^ 2)) x :=
    ((hasDerivAt_id x).const_mul lam |>.congr_deriv (by ring)).prodMk
      (((hasDerivAt_inv hx.ne').const_mul y).congr_deriv (by ring))
  have hcomp := (hsk_fd (lam * x, y / x)).comp_hasDerivAt x harg
  have hlin : fderiv ℝ (Function.uncurry sk) (lam * x, y / x) (lam, -(y / x ^ 2)) =
      lam * fderiv ℝ (Function.uncurry sk) (lam * x, y / x) (1, 0) -
        (y / x ^ 2) * fderiv ℝ (Function.uncurry sk) (lam * x, y / x) (0, 1) := by
    have hvec : (lam, -(y / x ^ 2)) =
        lam • ((1 : ℝ), (0 : ℝ)) + (-(y / x ^ 2)) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hrp : HasDerivAt (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ))) x := by
    have hd := Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hx.ne')
    simpa [show (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) by norm_num] using hd
  have hsf : HasDerivAt (fun t ↦ skFactor lam sk t y) (skFactorDerivX lam sk x y) x :=
    (hrp.mul (hcomp.congr_deriv hlin)).congr_deriv (by dsimp [skFactorDerivX])
  have hev : (fun t ↦ K t y) =ᶠ[𝓝 x] fun t ↦ skFactor lam sk t y * √y := by
    filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
    exact physKernel_eq_skFactor hK ht hy.le
  rw [hev.deriv_eq]
  exact (hsf.mul_const √y).deriv

private lemma continuousOn_skFactor {lam : ℝ} {sk : ℝ → ℝ → ℝ}
    (hcd : ContDiff ℝ 1 (Function.uncurry sk)) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ContinuousOn (Function.uncurry (skFactor lam sk)) (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-(3 / 2 : ℝ)))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    ContinuousOn.rpow_const continuousOn_fst fun p hp ↦ Or.inl (lt_of_lt_of_le ha₀ hp.1.1).ne'
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (lam * p.1, p.2 / p.1))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    (continuousOn_const.mul continuousOn_fst).prodMk
      (continuousOn_snd.div continuousOn_fst fun p hp ↦ (lt_of_lt_of_le ha₀ hp.1.1).ne')
  exact h1.mul (hcd.continuous.continuousOn.comp h2 (Set.mapsTo_univ _ _))

private lemma continuousOn_skFactorDerivX {lam : ℝ} {sk : ℝ → ℝ → ℝ}
    (hcd : ContDiff ℝ 1 (Function.uncurry sk)) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ContinuousOn (Function.uncurry (skFactorDerivX lam sk)) (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) := by
  have hne : ∀ p ∈ Set.Icc a₀ 2 ×ˢ Set.Icc (0 : ℝ) 2, p.1 ≠ 0 :=
    fun p hp ↦ (lt_of_lt_of_le ha₀ hp.1.1).ne'
  have hrp1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-(3 / 2 : ℝ)))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    ContinuousOn.rpow_const continuousOn_fst fun p hp ↦ Or.inl (hne p hp)
  have hrp2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-(5 / 2 : ℝ)))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    ContinuousOn.rpow_const continuousOn_fst fun p hp ↦ Or.inl (hne p hp)
  have harg : ContinuousOn (fun p : ℝ × ℝ ↦ (lam * p.1, p.2 / p.1))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    (continuousOn_const.mul continuousOn_fst).prodMk (continuousOn_snd.div continuousOn_fst hne)
  have hfd : Continuous (fderiv ℝ (Function.uncurry sk)) := hcd.continuous_fderiv one_ne_zero
  have hdz : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry sk) (lam * p.1, p.2 / p.1) (1, 0))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    (hfd.clm_apply continuous_const).continuousOn.comp harg (Set.mapsTo_univ _ _)
  have hdσ : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry sk) (lam * p.1, p.2 / p.1) (0, 1))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    (hfd.clm_apply continuous_const).continuousOn.comp harg (Set.mapsTo_univ _ _)
  have hterm1 : ContinuousOn (fun p : ℝ × ℝ ↦
      -(3 / 2 : ℝ) * p.1 ^ (-(5 / 2 : ℝ)) * sk (lam * p.1) (p.2 / p.1))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    (continuousOn_const.mul hrp2).mul
      (hcd.continuous.continuousOn.comp harg (Set.mapsTo_univ _ _))
  have hterm2 : ContinuousOn (fun p : ℝ × ℝ ↦
      p.1 ^ (-(3 / 2 : ℝ)) *
        (lam * fderiv ℝ (Function.uncurry sk) (lam * p.1, p.2 / p.1) (1, 0) -
          (p.2 / p.1 ^ 2) * fderiv ℝ (Function.uncurry sk) (lam * p.1, p.2 / p.1) (0, 1)))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    hrp1.mul ((continuousOn_const.mul hdz).sub
      ((continuousOn_snd.div (continuousOn_fst.pow 2)
        fun p hp ↦ pow_ne_zero 2 (hne p hp)).mul hdσ))
  exact hterm1.add hterm2

private lemma hasDerivAt_skFactor {lam : ℝ} {sk : ℝ → ℝ → ℝ}
    (hcd : ContDiff ℝ 1 (Function.uncurry sk)) {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ skFactor lam sk t y) (skFactorDerivX lam sk x y) x := by
  have hsk_fd := (hcd.differentiable one_ne_zero (lam * x, y / x)).hasFDerivAt
  have harg : HasDerivAt (fun t : ℝ ↦ (lam * t, y / t)) (lam, -(y / x ^ 2)) x :=
    ((hasDerivAt_id x).const_mul lam |>.congr_deriv (by ring)).prodMk
      (((hasDerivAt_inv hx.ne').const_mul y).congr_deriv (by ring))
  have hcomp := hsk_fd.comp_hasDerivAt x harg
  have hlin : fderiv ℝ (Function.uncurry sk) (lam * x, y / x) (lam, -(y / x ^ 2)) =
      lam * fderiv ℝ (Function.uncurry sk) (lam * x, y / x) (1, 0) -
        (y / x ^ 2) * fderiv ℝ (Function.uncurry sk) (lam * x, y / x) (0, 1) := by
    have hvec : (lam, -(y / x ^ 2)) =
        lam • ((1 : ℝ), (0 : ℝ)) + (-(y / x ^ 2)) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hrp : HasDerivAt (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ))) x := by
    have hd := Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hx.ne')
    simpa [show (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) by norm_num] using hd
  exact (hrp.mul (hcomp.congr_deriv hlin)).congr_deriv (by dsimp [skFactorDerivX])

private lemma continuousOn_sqrt_mul_of_tendsto {Φ : ℝ → ℝ}
    (hΦc : ContinuousOn Φ (Set.Ioc (0 : ℝ) 2))
    (hΦ0 : Tendsto (fun y ↦ √y * Φ y) (𝓝[>] 0) (𝓝 0)) :
    ContinuousOn (fun y ↦ √y * Φ y) (Set.Icc 0 2) := by
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hypos
  · change Tendsto (fun z ↦ √z * Φ z) (𝓝[Set.Icc 0 2] 0) (𝓝 (√0 * Φ 0))
    rw [Real.sqrt_zero, zero_mul, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hΦ0 ε hε
    refine ⟨δ, hδpos, fun z hz hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hz.1 with rfl | hzpos
    · simpa [Real.sqrt_zero] using hε
    · exact hδ hzpos hdist
  · have hca : ContinuousWithinAt (fun z ↦ √z * Φ z) (Set.Ioc (0 : ℝ) 2) y :=
      Real.continuous_sqrt.continuousAt.continuousWithinAt.mul (hΦc y ⟨hypos, hy.2⟩)
    exact hca.mono_left (nhdsWithin_le_of_mem
      (mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, hypos, fun z hz ↦ ⟨hz.1, hz.2.2⟩⟩))

private lemma hasDerivWithinAt_volterraKernel_pair {lam : ℝ}
    {sk₁ sk₂ K₁ K₂ : ℝ → ℝ → ℝ}
    (hcd₁ : ContDiff ℝ 1 (Function.uncurry sk₁))
    (hcd₂ : ContDiff ℝ 1 (Function.uncurry sk₂))
    (hK₁ : ∀ x y, 0 < x → 0 ≤ y → K₁ x y = √(y / x) / x * sk₁ (lam * x) (y / x))
    (hK₂ : ∀ x y, 0 < x → 0 ≤ y → K₂ x y = √(y / x) / x * sk₂ (lam * x) (y / x))
    {Φ₁ Φ₂ : ℝ → ℝ}
    (hΦ₁c : ContinuousOn Φ₁ (Set.Ioc (0 : ℝ) 2))
    (hΦ₂c : ContinuousOn Φ₂ (Set.Ioc (0 : ℝ) 2))
    (hΦ₁0 : Tendsto (fun y ↦ √y * Φ₁ y) (𝓝[>] 0) (𝓝 0))
    (hΦ₂0 : Tendsto (fun y ↦ √y * Φ₂ y) (𝓝[>] 0) (𝓝 0))
    {a₀ xh : ℝ} (ha₀ : 0 < a₀) (hxh : xh ∈ Set.Icc a₀ 2) :
    HasDerivWithinAt
      (fun x ↦ ∫ y in (0 : ℝ)..x, K₁ x y * Φ₁ y + K₂ x y * Φ₂ y)
      ((K₁ xh xh * Φ₁ xh + K₂ xh xh * Φ₂ xh) +
        ∫ y in (0 : ℝ)..xh,
          (skFactorDerivX lam sk₁ xh y * (√y * Φ₁ y) +
            skFactorDerivX lam sk₂ xh y * (√y * Φ₂ y)))
      (Set.Icc a₀ 2) xh := by
  let F : ℝ → ℝ → ℝ := fun y x ↦
    skFactor lam sk₁ x y * (√y * Φ₁ y) + skFactor lam sk₂ x y * (√y * Φ₂ y)
  let Ft : ℝ → ℝ → ℝ := fun y x ↦
    skFactorDerivX lam sk₁ x y * (√y * Φ₁ y) + skFactorDerivX lam sk₂ x y * (√y * Φ₂ y)
  have hs₁ := continuousOn_sqrt_mul_of_tendsto hΦ₁c hΦ₁0
  have hs₂ := continuousOn_sqrt_mul_of_tendsto hΦ₂c hΦ₂0
  have hmaps : Set.MapsTo Prod.swap (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2)
      (Set.Icc a₀ 2 ×ˢ Set.Icc (0 : ℝ) 2) :=
    fun (q : ℝ × ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2) ↦ ⟨hq.2, hq.1⟩
  have hswap₁ : ContinuousOn (fun q : ℝ × ℝ ↦ skFactor lam sk₁ q.2 q.1)
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2) :=
    (continuousOn_skFactor hcd₁ ha₀).comp continuous_swap.continuousOn hmaps
  have hswap₂ : ContinuousOn (fun q : ℝ × ℝ ↦ skFactor lam sk₂ q.2 q.1)
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2) :=
    (continuousOn_skFactor hcd₂ ha₀).comp continuous_swap.continuousOn hmaps
  have hswapD₁ : ContinuousOn (fun q : ℝ × ℝ ↦ skFactorDerivX lam sk₁ q.2 q.1)
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2) :=
    (continuousOn_skFactorDerivX hcd₁ ha₀).comp continuous_swap.continuousOn hmaps
  have hswapD₂ : ContinuousOn (fun q : ℝ × ℝ ↦ skFactorDerivX lam sk₂ q.2 q.1)
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2) :=
    (continuousOn_skFactorDerivX hcd₂ ha₀).comp continuous_swap.continuousOn hmaps
  have hfst : Set.MapsTo Prod.fst (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2) (Set.Icc (0 : ℝ) 2) :=
    fun (q : ℝ × ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2) ↦ hq.1
  have hF : ContinuousOn (Function.uncurry F) (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2) :=
    (hswap₁.mul (hs₁.comp continuousOn_fst hfst)).add
      (hswap₂.mul (hs₂.comp continuousOn_fst hfst))
  have hFt : ContinuousOn (Function.uncurry Ft) (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2) :=
    (hswapD₁.mul (hs₁.comp continuousOn_fst hfst)).add
      (hswapD₂.mul (hs₂.comp continuousOn_fst hfst))
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (A := 0) (B := 2) (t₁ := a₀) (t₂ := 2) (a := 0) (s := id)
    hF hFt
    (fun y _ x hx ↦ (((hasDerivAt_skFactor hcd₁ (lt_of_lt_of_le ha₀ hx.1)).mul_const _).add
      ((hasDerivAt_skFactor hcd₂ (lt_of_lt_of_le ha₀ hx.1)).mul_const _)).hasDerivWithinAt)
    ⟨le_rfl, by norm_num⟩ hxh
    (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦
      ⟨le_trans ha₀.le hx.1, hx.2⟩)
    (hasDerivWithinAt_id xh (Set.Icc a₀ 2))
  have hcongr : ∀ x ∈ Set.Icc a₀ 2,
      (∫ y in (0 : ℝ)..x, F y x) = ∫ y in (0 : ℝ)..x, (K₁ x y * Φ₁ y + K₂ x y * Φ₂ y) := by
    intro x hx
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (le_trans ha₀.le hx.1)] at hy
    dsimp [F]
    rw [physKernel_eq_skFactor hK₁ (lt_of_lt_of_le ha₀ hx.1) hy.1,
      physKernel_eq_skFactor hK₂ (lt_of_lt_of_le ha₀ hx.1) hy.1]
    ring
  have hval : F xh xh = K₁ xh xh * Φ₁ xh + K₂ xh xh * Φ₂ xh := by
    dsimp [F]
    rw [physKernel_eq_skFactor hK₁ (lt_of_lt_of_le ha₀ hxh.1) (le_trans ha₀.le hxh.1),
      physKernel_eq_skFactor hK₂ (lt_of_lt_of_le ha₀ hxh.1) (le_trans ha₀.le hxh.1)]
    ring
  dsimp only [id_eq] at hleib
  rw [mul_one, hval] at hleib
  exact hleib.congr (fun x hx ↦ (hcongr x hx).symm) (hcongr xh hxh).symm

private lemma kernel_sk_eq_phys {lam : ℝ} :
    (∀ x y, 0 < x → 0 ≤ y → kernelXX lam x y = √(y / x) / x * scaledKXX (lam * x) (y / x)) ∧
    (∀ x y, 0 < x → 0 ≤ y → kernelXY lam x y = √(y / x) / x * scaledKXY (lam * x) (y / x)) ∧
    (∀ x y, 0 < x → 0 ≤ y → kernelYX lam x y = √(y / x) / x * scaledKYX (lam * x) (y / x)) ∧
    (∀ x y, 0 < x → 0 ≤ y → kernelYY lam x y = √(y / x) / x * scaledKYY (lam * x) (y / x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x y hx hy <;>
  · change (if 0 < x ∧ 0 ≤ y then _ else 0) = _
    exact ite_eq_left ⟨hx, hy⟩

private lemma integrableOn_kernel_mul {K f : ℝ → ℝ} {xh : ℝ}
    (hK : ContinuousOn K (Set.Icc (0 : ℝ) xh)) (hxh : 0 < xh)
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 2) volume) (hxh2 : xh ≤ 2) :
    IntegrableOn (fun y ↦ K y * f y) (Set.Ioo (0 : ℝ) xh) volume := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.bddAbove_image hK.abs)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM ⟨0, ⟨le_rfl, hxh.le⟩, rfl⟩)
  refine ((hf.mono_set (Set.Ioo_subset_Ioo_right hxh2)).norm.const_mul M).mono' ?_ ?_
  · exact ((hK.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      (hf.mono_set (Set.Ioo_subset_Ioo_right hxh2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM ⟨y, Set.Ioo_subset_Icc_self hy, rfl⟩) (abs_nonneg _)

private lemma continuousOn_kernel_slice_Icc {lam : ℝ} {sk K : ℝ → ℝ → ℝ}
    (hcd : ContDiff ℝ 1 (Function.uncurry sk))
    (hK : ∀ x y, 0 < x → 0 ≤ y → K x y = √(y / x) / x * sk (lam * x) (y / x))
    {xh : ℝ} (hxh : 0 < xh) :
    ContinuousOn (K xh) (Set.Icc (0 : ℝ) xh) := by
  have hc : ContinuousOn (fun y ↦ √(y / xh) / xh * sk (lam * xh) (y / xh)) (Set.Icc 0 xh) :=
    ((Real.continuous_sqrt.comp (continuous_id.div_const xh)).div_const xh).continuousOn.mul
      (hcd.continuous.continuousOn.comp
        ((continuousOn_const.prodMk (continuousOn_id.div_const xh))) (Set.mapsTo_univ _ _))
  exact hc.congr fun y hy ↦ hK xh y hxh hy.1

private lemma tendsto_intervalIntegral_left_zero {f : ℝ → ℝ} {xh : ℝ} (hxh : 0 < xh)
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) xh) volume) :
    Tendsto (fun ε : ℝ ↦ ∫ y in ε..xh, f y) (𝓝[>] 0) (𝓝 (∫ y in (0 : ℝ)..xh, f y)) := by
  have hint : IntervalIntegrable f volume 0 xh :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hxh.le).mpr hf
  have hc := intervalIntegral.continuousOn_primitive_interval' hint
    (by rw [Set.uIcc_of_le hxh.le]; exact ⟨le_rfl, hxh.le⟩)
  rw [Set.uIcc_of_le hxh.le] at hc
  have hsub : ∀ ε ∈ Set.Icc (0 : ℝ) xh,
      (∫ y in ε..xh, f y) = (∫ y in (0 : ℝ)..xh, f y) - ∫ y in (0 : ℝ)..ε, f y := by
    intro ε hε
    have h1 : Set.uIcc (0 : ℝ) ε ⊆ Set.uIcc (0 : ℝ) xh := by
      rw [Set.uIcc_of_le hε.1, Set.uIcc_of_le hxh.le]
      exact Set.Icc_subset_Icc_right hε.2
    have h2 : Set.uIcc ε xh ⊆ Set.uIcc (0 : ℝ) xh := by
      rw [Set.uIcc_of_le hε.2, Set.uIcc_of_le hxh.le]
      exact Set.Icc_subset_Icc_left hε.1
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set h1) (hint.mono_set h2)]
  have h0 : Tendsto (fun ε : ℝ ↦ (∫ y in (0 : ℝ)..xh, f y) - ∫ y in (0 : ℝ)..ε, f y)
      (𝓝[>] 0) (𝓝 ((∫ y in (0 : ℝ)..xh, f y) - ∫ y in (0 : ℝ)..(0 : ℝ), f y)) :=
    tendsto_const_nhds.sub
      ((hc 0 ⟨le_rfl, hxh.le⟩).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hxh)))
  rw [intervalIntegral.integral_same, sub_zero] at h0
  exact h0.congr' (Eventually.mono (Icc_mem_nhdsGT hxh) fun ε hε ↦ (hsub ε hε).symm)

private lemma ibp_kernel_spatial_pair_Icc
    {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁_c1 : ContDiffOn ℝ 1 (Function.uncurry K₁) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hK₂_c1 : ContDiffOn ℝ 1 (Function.uncurry K₂) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {Φ₁ Φ₂ : ℝ → ℝ}
    (hΦ₁ : ContDiffOn ℝ 1 Φ₁ (Set.Ioc (0 : ℝ) 2))
    (hΦ₂ : ContDiffOn ℝ 1 Φ₂ (Set.Ioc (0 : ℝ) 2))
    {xh ε : ℝ} (hε : 0 < ε) (hεxh : ε < xh) (hxh2 : xh ≤ 2) :
    (∫ y in ε..xh,
      (K₁ xh y * (deriv Φ₁ y + Φ₂ y / (2 * y)) + K₂ xh y * (-deriv Φ₂ y - Φ₁ y / (2 * y)))) =
      (K₁ xh xh * Φ₁ xh - K₂ xh xh * Φ₂ xh) - (K₁ xh ε * Φ₁ ε - K₂ xh ε * Φ₂ ε) +
        ∫ y in ε..xh,
          ((-deriv (fun t ↦ K₁ xh t) y - 1 / (2 * y) * K₂ xh y) * Φ₁ y +
            (deriv (fun t ↦ K₂ xh t) y + 1 / (2 * y) * K₁ xh y) * Φ₂ y) := by
  have hxh : 0 < xh := lt_trans hε hεxh
  have hIcc : Set.Icc ε xh ⊆ Set.Ioc (0 : ℝ) 2 :=
    fun y hy ↦ ⟨lt_of_lt_of_le hε hy.1, hy.2.trans hxh2⟩
  let dΦ₁ : ℝ → ℝ := derivWithin Φ₁ (Set.Ioc (0 : ℝ) 2)
  let dΦ₂ : ℝ → ℝ := derivWithin Φ₂ (Set.Ioc (0 : ℝ) 2)
  let dK₁ : ℝ → ℝ := fun y ↦ deriv (fun t ↦ K₁ xh t) y
  let dK₂ : ℝ → ℝ := fun y ↦ deriv (fun t ↦ K₂ xh t) y
  have hK₁_slice : ContDiffOn ℝ 1 (fun t ↦ K₁ xh t) (Set.Ioi (0 : ℝ)) :=
    hK₁_c1.comp (contDiffOn_const.prodMk contDiffOn_id) fun t ht ↦ ⟨hxh, ht⟩
  have hK₂_slice : ContDiffOn ℝ 1 (fun t ↦ K₂ xh t) (Set.Ioi (0 : ℝ)) :=
    hK₂_c1.comp (contDiffOn_const.prodMk contDiffOn_id) fun t ht ↦ ⟨hxh, ht⟩
  have hK₁_cont : ContinuousOn (K₁ xh) (Set.Icc ε xh) :=
    hK₁_slice.continuousOn.mono fun y hy ↦ (hIcc hy).1
  have hK₂_cont : ContinuousOn (K₂ xh) (Set.Icc ε xh) :=
    hK₂_slice.continuousOn.mono fun y hy ↦ (hIcc hy).1
  have hdK₁_cont : ContinuousOn dK₁ (Set.Icc ε xh) :=
    ((hK₁_slice.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl).mono
      fun y hy ↦ (hIcc hy).1).congr fun y hy ↦
        (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (hIcc hy).1)).symm
  have hdK₂_cont : ContinuousOn dK₂ (Set.Icc ε xh) :=
    ((hK₂_slice.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl).mono
      fun y hy ↦ (hIcc hy).1).congr fun y hy ↦
        (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (hIcc hy).1)).symm
  have hΦ₁_cont : ContinuousOn Φ₁ (Set.Icc ε xh) := hΦ₁.continuousOn.mono hIcc
  have hΦ₂_cont : ContinuousOn Φ₂ (Set.Icc ε xh) := hΦ₂.continuousOn.mono hIcc
  have hdΦ₁_cont : ContinuousOn dΦ₁ (Set.Icc ε xh) :=
    (hΦ₁.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 2) le_rfl).mono hIcc
  have hdΦ₂_cont : ContinuousOn dΦ₂ (Set.Icc ε xh) :=
    (hΦ₂.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 2) le_rfl).mono hIcc
  have hibp₁ : (∫ y in ε..xh, K₁ xh y * dΦ₁ y) =
      (K₁ xh xh * Φ₁ xh - K₁ xh ε * Φ₁ ε) - ∫ y in ε..xh, dK₁ y * Φ₁ y := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hεxh.le).mpr hdK₁_cont.integrableOn_Icc)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hεxh.le).mpr hdΦ₁_cont.integrableOn_Icc)
    · rw [Set.uIcc_of_le hεxh.le] at hy
      exact ((hK₁_slice.contDiffAt (isOpen_Ioi.mem_nhds (hIcc hy).1)).differentiableAt
        one_ne_zero).hasDerivAt.hasDerivWithinAt
    · rw [Set.uIcc_of_le hεxh.le] at hy ⊢
      exact ((hΦ₁.differentiableOn one_ne_zero y (hIcc hy)).hasDerivWithinAt).mono hIcc
  have hibp₂ : (∫ y in ε..xh, K₂ xh y * dΦ₂ y) =
      (K₂ xh xh * Φ₂ xh - K₂ xh ε * Φ₂ ε) - ∫ y in ε..xh, dK₂ y * Φ₂ y := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hεxh.le).mpr hdK₂_cont.integrableOn_Icc)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hεxh.le).mpr hdΦ₂_cont.integrableOn_Icc)
    · rw [Set.uIcc_of_le hεxh.le] at hy
      exact ((hK₂_slice.contDiffAt (isOpen_Ioi.mem_nhds (hIcc hy).1)).differentiableAt
        one_ne_zero).hasDerivAt.hasDerivWithinAt
    · rw [Set.uIcc_of_le hεxh.le] at hy ⊢
      exact ((hΦ₂.differentiableOn one_ne_zero y (hIcc hy)).hasDerivWithinAt).mono hIcc
  have hdiv_cont : ContinuousOn (fun y : ℝ ↦ 1 / (2 * y)) (Set.Icc ε xh) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun y hy ↦ mul_ne_zero two_ne_zero (hIcc hy).1.ne'
  have hint_l1 : IntervalIntegrable (fun y ↦ K₁ xh y * dΦ₁ y) volume ε xh :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεxh.le).mpr
      (hK₁_cont.mul hdΦ₁_cont).integrableOn_Icc
  have hint_l2 : IntervalIntegrable (fun y ↦ -(K₂ xh y * dΦ₂ y)) volume ε xh :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεxh.le).mpr
      (hK₂_cont.mul hdΦ₂_cont).neg.integrableOn_Icc
  have hint_c : IntervalIntegrable
      (fun y ↦ K₁ xh y * (Φ₂ y / (2 * y)) - K₂ xh y * (Φ₁ y / (2 * y))) volume ε xh :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεxh.le).mpr
      (((hK₁_cont.mul (hΦ₂_cont.mul hdiv_cont)).congr fun y _ ↦ by
        simp only [Pi.mul_apply]; ring).sub
        ((hK₂_cont.mul (hΦ₁_cont.mul hdiv_cont)).congr fun y _ ↦ by
          simp only [Pi.mul_apply]; ring)).integrableOn_Icc
  have hint_r1 : IntervalIntegrable (fun y ↦ -(dK₁ y * Φ₁ y)) volume ε xh :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεxh.le).mpr
      (hdK₁_cont.mul hΦ₁_cont).neg.integrableOn_Icc
  have hint_r2 : IntervalIntegrable (fun y ↦ dK₂ y * Φ₂ y) volume ε xh :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεxh.le).mpr
      (hdK₂_cont.mul hΦ₂_cont).integrableOn_Icc
  have hcongr_lhs : (∫ y in ε..xh,
      (K₁ xh y * (deriv Φ₁ y + Φ₂ y / (2 * y)) + K₂ xh y * (-deriv Φ₂ y - Φ₁ y / (2 * y)))) =
      ∫ y in ε..xh,
        (K₁ xh y * dΦ₁ y + -(K₂ xh y * dΦ₂ y) +
          (K₁ xh y * (Φ₂ y / (2 * y)) - K₂ xh y * (Φ₁ y / (2 * y)))) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hεxh.le fun y hy ↦ ?_
    have hy02 : Set.Ioc (0 : ℝ) 2 ∈ 𝓝 y :=
      mem_nhds_iff.mpr ⟨Set.Ioo 0 2, Set.Ioo_subset_Ioc_self, isOpen_Ioo,
        ⟨lt_trans hε hy.1, hy.2.trans_le hxh2⟩⟩
    have h1 : dΦ₁ y = deriv Φ₁ y := derivWithin_of_mem_nhds hy02
    have h2 : dΦ₂ y = deriv Φ₂ y := derivWithin_of_mem_nhds hy02
    rw [← h1, ← h2]; ring
  have hcongr_rhs : (∫ y in ε..xh,
      ((-dK₁ y - 1 / (2 * y) * K₂ xh y) * Φ₁ y + (dK₂ y + 1 / (2 * y) * K₁ xh y) * Φ₂ y)) =
      ∫ y in ε..xh,
        (-(dK₁ y * Φ₁ y) + dK₂ y * Φ₂ y +
          (K₁ xh y * (Φ₂ y / (2 * y)) - K₂ xh y * (Φ₁ y / (2 * y)))) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_; ring
  rw [hcongr_lhs, hcongr_rhs,
    intervalIntegral.integral_add (hint_l1.add hint_l2) hint_c,
    intervalIntegral.integral_add hint_l1 hint_l2, intervalIntegral.integral_neg,
    intervalIntegral.integral_add (hint_r1.add hint_r2) hint_c,
    intervalIntegral.integral_add hint_r1 hint_r2, intervalIntegral.integral_neg,
    hibp₁, hibp₂]
  ring

private lemma hasDerivAt_volterraKernel_pair {lam : ℝ}
    {sk₁ sk₂ K₁ K₂ : ℝ → ℝ → ℝ}
    (hcd₁ : ContDiff ℝ 1 (Function.uncurry sk₁))
    (hcd₂ : ContDiff ℝ 1 (Function.uncurry sk₂))
    (hK₁ : ∀ x y, 0 < x → 0 ≤ y → K₁ x y = √(y / x) / x * sk₁ (lam * x) (y / x))
    (hK₂ : ∀ x y, 0 < x → 0 ≤ y → K₂ x y = √(y / x) / x * sk₂ (lam * x) (y / x))
    {Φ₁ Φ₂ : ℝ → ℝ}
    (hΦ₁c : ContinuousOn Φ₁ (Set.Ioc (0 : ℝ) 2))
    (hΦ₂c : ContinuousOn Φ₂ (Set.Ioc (0 : ℝ) 2))
    (hΦ₁0 : Tendsto (fun y ↦ √y * Φ₁ y) (𝓝[>] 0) (𝓝 0))
    (hΦ₂0 : Tendsto (fun y ↦ √y * Φ₂ y) (𝓝[>] 0) (𝓝 0))
    {xh : ℝ} (hxh : xh ∈ Set.Ioo (0 : ℝ) 2) :
    HasDerivAt
      (fun x ↦ ∫ y in (0 : ℝ)..x, K₁ x y * Φ₁ y + K₂ x y * Φ₂ y)
      ((K₁ xh xh * Φ₁ xh + K₂ xh xh * Φ₂ xh) +
        ∫ y in (0 : ℝ)..xh,
          (skFactorDerivX lam sk₁ xh y * (√y * Φ₁ y) +
            skFactorDerivX lam sk₂ xh y * (√y * Φ₂ y)))
      xh := by
  have ha₀ : 0 < xh / 2 := half_pos hxh.1
  have hw := hasDerivWithinAt_volterraKernel_pair hcd₁ hcd₂ hK₁ hK₂ hΦ₁c hΦ₂c hΦ₁0 hΦ₂0 ha₀
    ⟨by linarith [hxh.1], hxh.2.le⟩
  exact hw.hasDerivAt (Icc_mem_nhds (by linarith [hxh.1]) hxh.2)

private lemma integrableOn_kernel_riemannSpatial_pair {lam : ℝ}
    {sk K : ℝ → ℝ → ℝ} (hcd : ContDiff ℝ 1 (Function.uncurry sk))
    (hK : ∀ x y, 0 < x → 0 ≤ y → K x y = √(y / x) / x * sk (lam * x) (y / x))
    {f : ℝ → ℝ} (hf : IntegrableOn (fun y ↦ √y * f y) (Set.Ioo (0 : ℝ) 2) volume)
    {xh : ℝ} (hxh : xh ∈ Set.Ioc (0 : ℝ) 2) :
    IntegrableOn (fun y ↦ K xh y * f y) (Set.Ioo (0 : ℝ) xh) volume := by
  have hc : ContinuousOn (skFactor lam sk xh) (Set.Icc (0 : ℝ) xh) :=
    ((continuousOn_skFactor hcd hxh.1).comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ ⟨⟨le_rfl, hxh.2⟩, ⟨hy.1, hy.2.trans hxh.2⟩⟩)
  have heq : (Set.Ioo (0 : ℝ) xh).EqOn (fun y ↦ K xh y * f y)
      fun y ↦ skFactor lam sk xh y * (√y * f y) := fun y hy ↦ by
    dsimp only
    rw [physKernel_eq_skFactor hK hxh.1 hy.1.le]; ring
  exact (integrableOn_kernel_mul hc hxh.1 hf hxh.2).congr_fun
    (fun y hy ↦ (heq hy).symm) measurableSet_Ioo

private lemma tendsto_kernel_mul_zero {K : ℝ → ℝ → ℝ}
    (hK : ∃ C > 0, ∀ xh yh : ℝ, 0 < xh → xh ≤ 2 → 0 ≤ yh → yh ≤ xh →
      |K xh yh| ≤ C * √(yh / xh))
    {Φ : ℝ → ℝ} (hΦ0 : Tendsto (fun y ↦ √y * Φ y) (𝓝[>] 0) (𝓝 0))
    {xh : ℝ} (hxh : xh ∈ Set.Ioc (0 : ℝ) 2) :
    Tendsto (fun ε : ℝ ↦ K xh ε * Φ ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hK
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (g := fun ε : ℝ ↦ (C / √xh) * |√ε * Φ ε|) ?_ ?_ ?_)
  · filter_upwards with _
    exact norm_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT hxh.1] with ε hε
    rw [Real.norm_eq_abs, abs_mul]
    have hKε := hC xh ε hxh.1 hxh.2 hε.1.le hε.2.le
    rw [Real.sqrt_div hε.1.le] at hKε
    calc |K xh ε| * |Φ ε|
        ≤ (C * (√ε / √xh)) * |Φ ε| := mul_le_mul_of_nonneg_right hKε (abs_nonneg _)
      _ = (C / √xh) * |√ε * Φ ε| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg ε)]; ring
  · have hlim : Tendsto (fun ε : ℝ ↦ (C / √xh) * |√ε * Φ ε|) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul (hΦ0.abs)
    exact hlim

private lemma volterraBracketA_eq {lam : ℝ} (Φ : ℝ → ℝ × ℝ) (xh : ℝ) :
    (backstepTransformPointwise lam Φ xh).1 = Real.exp (lam * xh) *
      ((Φ xh).1 - ∫ yh in (0 : ℝ)..xh,
        kernelXX lam xh yh * (Φ yh).1 + kernelXY lam xh yh * (Φ yh).2) := rfl

private lemma volterraBracketB_eq {lam : ℝ} (Φ : ℝ → ℝ × ℝ) (xh : ℝ) :
    (backstepTransformPointwise lam Φ xh).2 = Real.exp (-lam * xh) *
      ((Φ xh).2 - ∫ yh in (0 : ℝ)..xh,
        kernelYX lam xh yh * (Φ yh).1 + kernelYY lam xh yh * (Φ yh).2) := rfl

/-- Integration-by-parts residual identity \eqref{eq:identA} on `[ε, x̂]` for `0 < ε < x̂ < 2`:
isolating the diagonal datum and the kernel PDE integrals after integrating the singular
transport spatial operator by parts. -/
theorem backstepTransformPointwise_identA_Ioc (lam : ℝ) {Φ : ℝ → ℝ × ℝ}
    (hΦ₁ : ContDiffOn ℝ 1 (fun y ↦ (Φ y).1) (Set.Ioc (0 : ℝ) 2))
    (hΦ₂ : ContDiffOn ℝ 1 (fun y ↦ (Φ y).2) (Set.Ioc (0 : ℝ) 2))
    (hΦ₁0 : Tendsto (fun y ↦ √y * (Φ y).1) (𝓝[>] 0) (𝓝 0))
    (hΦ₂0 : Tendsto (fun y ↦ √y * (Φ y).2) (𝓝[>] 0) (𝓝 0))
    {xh ε : ℝ} (hε : 0 < ε) (hεxh : ε < xh) (hxh2 : xh < 2) :
    let a : ℝ → ℝ := fun x ↦ (Φ x).1 - ∫ yh in (0 : ℝ)..x,
      kernelXX lam x yh * (Φ yh).1 + kernelXY lam x yh * (Φ yh).2
    let b : ℝ → ℝ := fun x ↦ (Φ x).2 - ∫ yh in (0 : ℝ)..x,
      kernelYX lam x yh * (Φ yh).1 + kernelYY lam x yh * (Φ yh).2
    let atTerm : ℝ := (riemannSpatialOp Φ xh).1 - ∫ yh in ε..xh,
      (kernelXX lam xh yh * (riemannSpatialOp Φ yh).1 +
        kernelXY lam xh yh * (riemannSpatialOp Φ yh).2)
    atTerm - deriv a xh - (Real.exp (-2 * lam * xh) / (2 * xh)) * b xh =
      (1 / (2 * xh) + 2 * kernelXY lam xh xh - Real.exp (-2 * lam * xh) / (2 * xh)) * (Φ xh).2 +
      (kernelXX lam xh ε * (Φ ε).1 - kernelXY lam xh ε * (Φ ε).2) +
      ∫ yh in (0 : ℝ)..ε,
        (deriv (fun t ↦ kernelXX lam t yh) xh * (Φ yh).1 +
          deriv (fun t ↦ kernelXY lam t yh) xh * (Φ yh).2 +
          (Real.exp (-2 * lam * xh) / (2 * xh)) *
            (kernelYX lam xh yh * (Φ yh).1 + kernelYY lam xh yh * (Φ yh).2)) := by
  intro a b atTerm
  have hxh_pos : 0 < xh := lt_trans hε hεxh
  have hxh_mem : xh ∈ Set.Ioo (0 : ℝ) 2 := ⟨hxh_pos, hxh2⟩
  obtain ⟨hsk1, hsk2, hsk3, hsk4⟩ := kernel_sk_eq_phys (lam := lam)
  have hΦ₁_at : HasDerivAt (fun x ↦ (Φ x).1) (deriv (fun x ↦ (Φ x).1) xh) xh :=
    ((hΦ₁.contDiffAt (mem_nhds_iff.mpr
      ⟨Set.Ioo 0 2, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hxh_mem⟩)).differentiableAt
      one_ne_zero).hasDerivAt
  have hint_deriv := hasDerivAt_volterraKernel_pair scaledK_contDiff_one.1 scaledK_contDiff_one.2.1
    hsk1 hsk2 hΦ₁.continuousOn hΦ₂.continuousOn hΦ₁0 hΦ₂0 hxh_mem
  have ha_deriv : deriv a xh = deriv (fun x ↦ (Φ x).1) xh -
      ((kernelXX lam xh xh * (Φ xh).1 + kernelXY lam xh xh * (Φ xh).2) +
        ∫ y in (0 : ℝ)..xh,
          (skFactorDerivX lam scaledKXX xh y * (√y * (Φ y).1) +
            skFactorDerivX lam scaledKXY xh y * (√y * (Φ y).2))) :=
    (hΦ₁_at.sub hint_deriv).deriv
  have hibp := ibp_kernel_spatial_pair_Icc (kernel_contDiffOn lam).1 (kernel_contDiffOn lam).2.1
    hΦ₁ hΦ₂ hε hεxh hxh2.le
  have hrop_fst : (riemannSpatialOp Φ xh).1 =
      deriv (fun y ↦ (Φ y).1) xh + (Φ xh).2 / (2 * xh) := rfl
  have hrop_congr : (∫ y in ε..xh,
      (kernelXX lam xh y * (riemannSpatialOp Φ y).1 +
        kernelXY lam xh y * (riemannSpatialOp Φ y).2)) =
      ∫ y in ε..xh,
        (kernelXX lam xh y * (deriv (fun t ↦ (Φ t).1) y + (Φ y).2 / (2 * y)) +
          kernelXY lam xh y * (-deriv (fun t ↦ (Φ t).2) y - (Φ y).1 / (2 * y))) := rfl
  have hs₁ := continuousOn_sqrt_mul_of_tendsto hΦ₁.continuousOn hΦ₁0
  have hs₂ := continuousOn_sqrt_mul_of_tendsto hΦ₂.continuousOn hΦ₂0
  let p : ℝ := Real.exp (-2 * lam * xh) / (2 * xh)
  let G : ℝ → ℝ := fun y ↦
    (skFactorDerivX lam scaledKXX xh y * (√y * (Φ y).1) +
      skFactorDerivX lam scaledKXY xh y * (√y * (Φ y).2)) +
    p * (kernelYX lam xh y * (Φ y).1 + kernelYY lam xh y * (Φ y).2)
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) xh) := by
    have hD1 : ContinuousOn (skFactorDerivX lam scaledKXX xh) (Set.Icc (0 : ℝ) xh) :=
      (continuousOn_skFactorDerivX scaledK_contDiff_one.1 hxh_pos).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨⟨le_rfl, hxh2.le⟩, ⟨hy.1, hy.2.trans hxh2.le⟩⟩
    have hD2 : ContinuousOn (skFactorDerivX lam scaledKXY xh) (Set.Icc (0 : ℝ) xh) :=
      (continuousOn_skFactorDerivX scaledK_contDiff_one.2.1 hxh_pos).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨⟨le_rfl, hxh2.le⟩, ⟨hy.1, hy.2.trans hxh2.le⟩⟩
    have hs₁_xh : ContinuousOn (fun y ↦ √y * (Φ y).1) (Set.Icc (0 : ℝ) xh) :=
      hs₁.mono (Set.Icc_subset_Icc_right hxh2.le)
    have hs₂_xh : ContinuousOn (fun y ↦ √y * (Φ y).2) (Set.Icc (0 : ℝ) xh) :=
      hs₂.mono (Set.Icc_subset_Icc_right hxh2.le)
    have hK3Φ : ContinuousOn (fun y ↦ kernelYX lam xh y * (Φ y).1) (Set.Icc (0 : ℝ) xh) := by
      have hS3 : ContinuousOn (skFactor lam scaledKYX xh) (Set.Icc (0 : ℝ) xh) :=
        (continuousOn_skFactor scaledK_contDiff_one.2.2.1 hxh_pos).comp
          (continuousOn_const.prodMk continuousOn_id)
          fun y hy ↦ ⟨⟨le_rfl, hxh2.le⟩, ⟨hy.1, hy.2.trans hxh2.le⟩⟩
      exact (hS3.mul hs₁_xh).congr fun y hy ↦ by
        dsimp only [Pi.mul_apply]
        rw [physKernel_eq_skFactor hsk3 hxh_pos hy.1]; ring
    have hK4Φ : ContinuousOn (fun y ↦ kernelYY lam xh y * (Φ y).2) (Set.Icc (0 : ℝ) xh) := by
      have hS4 : ContinuousOn (skFactor lam scaledKYY xh) (Set.Icc (0 : ℝ) xh) :=
        (continuousOn_skFactor scaledK_contDiff_one.2.2.2 hxh_pos).comp
          (continuousOn_const.prodMk continuousOn_id)
          fun y hy ↦ ⟨⟨le_rfl, hxh2.le⟩, ⟨hy.1, hy.2.trans hxh2.le⟩⟩
      exact (hS4.mul hs₂_xh).congr fun y hy ↦ by
        dsimp only [Pi.mul_apply]
        rw [physKernel_eq_skFactor hsk4 hxh_pos hy.1]; ring
    exact ((hD1.mul hs₁_xh).add (hD2.mul hs₂_xh)).add (continuousOn_const.mul (hK3Φ.add hK4Φ))
  have hK12_cont : ContinuousOn
      (fun y ↦ skFactorDerivX lam scaledKXX xh y * (√y * (Φ y).1) +
        skFactorDerivX lam scaledKXY xh y * (√y * (Φ y).2)) (Set.Icc (0 : ℝ) xh) := by
    have hD1 : ContinuousOn (skFactorDerivX lam scaledKXX xh) (Set.Icc (0 : ℝ) xh) :=
      (continuousOn_skFactorDerivX scaledK_contDiff_one.1 hxh_pos).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨⟨le_rfl, hxh2.le⟩, ⟨hy.1, hy.2.trans hxh2.le⟩⟩
    have hD2 : ContinuousOn (skFactorDerivX lam scaledKXY xh) (Set.Icc (0 : ℝ) xh) :=
      (continuousOn_skFactorDerivX scaledK_contDiff_one.2.1 hxh_pos).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨⟨le_rfl, hxh2.le⟩, ⟨hy.1, hy.2.trans hxh2.le⟩⟩
    exact (hD1.mul (hs₁.mono (Set.Icc_subset_Icc_right hxh2.le))).add
      (hD2.mul (hs₂.mono (Set.Icc_subset_Icc_right hxh2.le)))
  have hK34_cont : ContinuousOn
      (fun y ↦ kernelYX lam xh y * (Φ y).1 + kernelYY lam xh y * (Φ y).2) (Set.Icc (0 : ℝ) xh) := by
    have hS3 : ContinuousOn (skFactor lam scaledKYX xh) (Set.Icc (0 : ℝ) xh) :=
      (continuousOn_skFactor scaledK_contDiff_one.2.2.1 hxh_pos).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨⟨le_rfl, hxh2.le⟩, ⟨hy.1, hy.2.trans hxh2.le⟩⟩
    have hS4 : ContinuousOn (skFactor lam scaledKYY xh) (Set.Icc (0 : ℝ) xh) :=
      (continuousOn_skFactor scaledK_contDiff_one.2.2.2 hxh_pos).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨⟨le_rfl, hxh2.le⟩, ⟨hy.1, hy.2.trans hxh2.le⟩⟩
    exact ((hS3.mul (hs₁.mono (Set.Icc_subset_Icc_right hxh2.le))).congr fun y hy ↦ by
        dsimp only [Pi.mul_apply]
        rw [physKernel_eq_skFactor hsk3 hxh_pos hy.1]; ring).add
      ((hS4.mul (hs₂.mono (Set.Icc_subset_Icc_right hxh2.le))).congr fun y hy ↦ by
        dsimp only [Pi.mul_apply]
        rw [physKernel_eq_skFactor hsk4 hxh_pos hy.1]; ring)
  have hG_int_eq :
      (∫ y in (0 : ℝ)..xh,
        (skFactorDerivX lam scaledKXX xh y * (√y * (Φ y).1) +
          skFactorDerivX lam scaledKXY xh y * (√y * (Φ y).2))) +
      p * (∫ y in (0 : ℝ)..xh, kernelYX lam xh y * (Φ y).1 + kernelYY lam xh y * (Φ y).2) =
      (∫ y in (0 : ℝ)..ε, G y) + ∫ y in ε..xh, G y := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hK12_cont.intervalIntegrable_of_Icc hxh_pos.le)
        ((hK34_cont.const_mul p).intervalIntegrable_of_Icc hxh_pos.le),
      intervalIntegral.integral_add_adjacent_intervals
        ((hG_cont.mono (Set.Icc_subset_Icc_right hεxh.le)).intervalIntegrable_of_Icc hε.le)
        ((hG_cont.mono (Set.Icc_subset_Icc_left hε.le)).intervalIntegrable_of_Icc hεxh.le)]
  have hcancel : ∫ y in ε..xh, G y =
      ∫ y in ε..xh,
        ((-deriv (fun t ↦ kernelXX lam xh t) y - 1 / (2 * y) * kernelXY lam xh y) * (Φ y).1 +
          (deriv (fun t ↦ kernelXY lam xh t) y + 1 / (2 * y) * kernelXX lam xh y) * (Φ y).2) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hεxh.le fun y hy ↦ ?_
    have hy_pos : 0 < y := lt_trans hε hy.1
    have hpde1 := kernel_pde_xx lam hxh_pos hy_pos
    have hpde2 := kernel_pde_xy lam hxh_pos hy_pos
    have hd1 := kernel_derivX_eq_skFactorDerivX scaledK_contDiff_one.1 hsk1 hxh_pos hy_pos
    have hd2 := kernel_derivX_eq_skFactorDerivX scaledK_contDiff_one.2.1 hsk2 hxh_pos hy_pos
    dsimp only [G, p]
    rw [show skFactorDerivX lam scaledKXX xh y * (√y * (Φ y).1) =
        deriv (fun t ↦ kernelXX lam t y) xh * (Φ y).1 by rw [hd1]; ring,
      show skFactorDerivX lam scaledKXY xh y * (√y * (Φ y).2) =
        deriv (fun t ↦ kernelXY lam t y) xh * (Φ y).2 by rw [hd2]; ring]
    linear_combination (Φ y).1 * hpde1 + (Φ y).2 * hpde2
  have hG_int_congr : (∫ yh in (0 : ℝ)..ε, G yh) =
      ∫ yh in (0 : ℝ)..ε,
        (deriv (fun t ↦ kernelXX lam t yh) xh * (Φ yh).1 +
          deriv (fun t ↦ kernelXY lam t yh) xh * (Φ yh).2 +
          (Real.exp (-2 * lam * xh) / (2 * xh)) *
            (kernelYX lam xh yh * (Φ yh).1 + kernelYY lam xh yh * (Φ yh).2)) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hε.le fun yh hyh ↦ ?_
    have hd1 := kernel_derivX_eq_skFactorDerivX scaledK_contDiff_one.1 hsk1 hxh_pos hyh.1
    have hd2 := kernel_derivX_eq_skFactorDerivX scaledK_contDiff_one.2.1 hsk2 hxh_pos hyh.1
    dsimp only [G, p]
    rw [hd1, hd2]
    ring
  dsimp only [atTerm, b]
  rw [hrop_fst, hrop_congr, hibp, ha_deriv]
  have hstep :
      (deriv (fun y ↦ (Φ y).1) xh + (Φ xh).2 / (2 * xh) -
        ((kernelXX lam xh xh * (Φ xh).1 - kernelXY lam xh xh * (Φ xh).2) -
          (kernelXX lam xh ε * (Φ ε).1 - kernelXY lam xh ε * (Φ ε).2) +
          ∫ y in ε..xh,
            ((-deriv (fun t ↦ kernelXX lam xh t) y - 1 / (2 * y) * kernelXY lam xh y) * (Φ y).1 +
              (deriv (fun t ↦ kernelXY lam xh t) y + 1 / (2 * y) * kernelXX lam xh y) *
                (Φ y).2))) -
        (deriv (fun x ↦ (Φ x).1) xh -
          ((kernelXX lam xh xh * (Φ xh).1 + kernelXY lam xh xh * (Φ xh).2) +
            ∫ y in (0 : ℝ)..xh,
              (skFactorDerivX lam scaledKXX xh y * (√y * (Φ y).1) +
                skFactorDerivX lam scaledKXY xh y * (√y * (Φ y).2)))) -
        p * ((Φ xh).2 - ∫ y in (0 : ℝ)..xh,
          kernelYX lam xh y * (Φ y).1 + kernelYY lam xh y * (Φ y).2) =
      (1 / (2 * xh) + 2 * kernelXY lam xh xh - p) * (Φ xh).2 +
        (kernelXX lam xh ε * (Φ ε).1 - kernelXY lam xh ε * (Φ ε).2) +
        (((∫ y in (0 : ℝ)..xh,
            (skFactorDerivX lam scaledKXX xh y * (√y * (Φ y).1) +
              skFactorDerivX lam scaledKXY xh y * (√y * (Φ y).2))) +
          p * ∫ y in (0 : ℝ)..xh, kernelYX lam xh y * (Φ y).1 + kernelYY lam xh y * (Φ y).2) -
          ∫ y in ε..xh,
            ((-deriv (fun t ↦ kernelXX lam xh t) y - 1 / (2 * y) * kernelXY lam xh y) * (Φ y).1 +
              (deriv (fun t ↦ kernelXY lam xh t) y + 1 / (2 * y) * kernelXX lam xh y) *
                (Φ y).2)) := by
    ring
  rw [show Real.exp (-2 * lam * xh) / (2 * xh) * ((Φ xh).2 -
      ∫ yh in (0 : ℝ)..xh, kernelYX lam xh yh * (Φ yh).1 + kernelYY lam xh yh * (Φ yh).2) =
      p * ((Φ xh).2 - ∫ y in (0 : ℝ)..xh,
        kernelYX lam xh y * (Φ y).1 + kernelYY lam xh y * (Φ y).2) from rfl,
    hstep, hG_int_eq, hcancel, hG_int_congr]
  dsimp only [p]
  ring

private lemma volterraBracketA_spatial_eq (lam : ℝ) {Φ : ℝ → ℝ × ℝ}
    (hΦ₁ : ContDiffOn ℝ 1 (fun y ↦ (Φ y).1) (Set.Ioc (0 : ℝ) 2))
    (hΦ₂ : ContDiffOn ℝ 1 (fun y ↦ (Φ y).2) (Set.Ioc (0 : ℝ) 2))
    (hΦ₁0 : Tendsto (fun y ↦ √y * (Φ y).1) (𝓝[>] 0) (𝓝 0))
    (hΦ₂0 : Tendsto (fun y ↦ √y * (Φ y).2) (𝓝[>] 0) (𝓝 0))
    (hA₁ : IntegrableOn (fun y ↦ √y * (riemannSpatialOp Φ y).1) (Set.Ioo (0 : ℝ) 2) volume)
    (hA₂ : IntegrableOn (fun y ↦ √y * (riemannSpatialOp Φ y).2) (Set.Ioo (0 : ℝ) 2) volume)
    {xh : ℝ} (hxh : xh ∈ Set.Ioo (0 : ℝ) 2) :
    let a : ℝ → ℝ := fun x ↦ (Φ x).1 - ∫ yh in (0 : ℝ)..x,
      kernelXX lam x yh * (Φ yh).1 + kernelXY lam x yh * (Φ yh).2
    let b : ℝ → ℝ := fun x ↦ (Φ x).2 - ∫ yh in (0 : ℝ)..x,
      kernelYX lam x yh * (Φ yh).1 + kernelYY lam x yh * (Φ yh).2
    deriv a xh + (Real.exp (-2 * lam * xh) / (2 * xh)) * b xh =
      (riemannSpatialOp Φ xh).1 - ∫ yh in (0 : ℝ)..xh,
        (kernelXX lam xh yh * (riemannSpatialOp Φ yh).1 +
          kernelXY lam xh yh * (riemannSpatialOp Φ yh).2) := by
  intro a b
  obtain ⟨hsk1, hsk2, hsk3, hsk4⟩ := kernel_sk_eq_phys (lam := lam)
  have hint_A : IntegrableOn (fun y ↦ kernelXX lam xh y * (riemannSpatialOp Φ y).1 +
      kernelXY lam xh y * (riemannSpatialOp Φ y).2) (Set.Ioo (0 : ℝ) xh) volume :=
    (integrableOn_kernel_riemannSpatial_pair scaledK_contDiff_one.1 hsk1 hA₁ ⟨hxh.1, hxh.2.le⟩).add
      (integrableOn_kernel_riemannSpatial_pair scaledK_contDiff_one.2.1 hsk2 hA₂ ⟨hxh.1, hxh.2.le⟩)
  have ht_lhs : Tendsto (fun ε : ℝ ↦
      ((riemannSpatialOp Φ xh).1 - ∫ yh in ε..xh,
        (kernelXX lam xh yh * (riemannSpatialOp Φ yh).1 +
          kernelXY lam xh yh * (riemannSpatialOp Φ yh).2)) -
      deriv a xh - (Real.exp (-2 * lam * xh) / (2 * xh)) * b xh) (𝓝[>] 0)
      (𝓝 (((riemannSpatialOp Φ xh).1 - ∫ yh in (0 : ℝ)..xh,
        (kernelXX lam xh yh * (riemannSpatialOp Φ yh).1 +
          kernelXY lam xh yh * (riemannSpatialOp Φ yh).2)) -
        deriv a xh - (Real.exp (-2 * lam * xh) / (2 * xh)) * b xh)) :=
    ((tendsto_const_nhds.sub (tendsto_intervalIntegral_left_zero hxh.1 hint_A)).sub
      tendsto_const_nhds).sub tendsto_const_nhds
  obtain ⟨C, hCpos, hC⟩ := kernel_abs_le_sqrt lam
  have hbd1 : Tendsto (fun ε : ℝ ↦ kernelXX lam xh ε * (Φ ε).1) (𝓝[>] 0) (𝓝 0) :=
    tendsto_kernel_mul_zero ⟨C, hCpos, fun x y hx hx2 hy hyx ↦ by
      have h := hC x y hx hx2 hy hyx
      linarith [abs_nonneg (kernelXY lam x y), abs_nonneg (kernelYX lam x y),
        abs_nonneg (kernelYY lam x y)]⟩ hΦ₁0 ⟨hxh.1, hxh.2.le⟩
  have hbd2 : Tendsto (fun ε : ℝ ↦ kernelXY lam xh ε * (Φ ε).2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_kernel_mul_zero ⟨C, hCpos, fun x y hx hx2 hy hyx ↦ by
      have h := hC x y hx hx2 hy hyx
      linarith [abs_nonneg (kernelXX lam x y), abs_nonneg (kernelYX lam x y),
        abs_nonneg (kernelYY lam x y)]⟩ hΦ₂0 ⟨hxh.1, hxh.2.le⟩
  have hs₁ := continuousOn_sqrt_mul_of_tendsto hΦ₁.continuousOn hΦ₁0
  have hs₂ := continuousOn_sqrt_mul_of_tendsto hΦ₂.continuousOn hΦ₂0
  let G : ℝ → ℝ := fun yh ↦
    (skFactorDerivX lam scaledKXX xh yh * (√yh * (Φ yh).1) +
      skFactorDerivX lam scaledKXY xh yh * (√yh * (Φ yh).2)) +
    (Real.exp (-2 * lam * xh) / (2 * xh)) *
      (kernelYX lam xh yh * (Φ yh).1 + kernelYY lam xh yh * (Φ yh).2)
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) xh) := by
    have hD1 : ContinuousOn (skFactorDerivX lam scaledKXX xh) (Set.Icc (0 : ℝ) xh) :=
      (continuousOn_skFactorDerivX scaledK_contDiff_one.1 hxh.1).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨⟨le_rfl, hxh.2.le⟩, ⟨hy.1, hy.2.trans hxh.2.le⟩⟩
    have hD2 : ContinuousOn (skFactorDerivX lam scaledKXY xh) (Set.Icc (0 : ℝ) xh) :=
      (continuousOn_skFactorDerivX scaledK_contDiff_one.2.1 hxh.1).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨⟨le_rfl, hxh.2.le⟩, ⟨hy.1, hy.2.trans hxh.2.le⟩⟩
    have hS3 : ContinuousOn (skFactor lam scaledKYX xh) (Set.Icc (0 : ℝ) xh) :=
      (continuousOn_skFactor scaledK_contDiff_one.2.2.1 hxh.1).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨⟨le_rfl, hxh.2.le⟩, ⟨hy.1, hy.2.trans hxh.2.le⟩⟩
    have hS4 : ContinuousOn (skFactor lam scaledKYY xh) (Set.Icc (0 : ℝ) xh) :=
      (continuousOn_skFactor scaledK_contDiff_one.2.2.2 hxh.1).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨⟨le_rfl, hxh.2.le⟩, ⟨hy.1, hy.2.trans hxh.2.le⟩⟩
    have hs₁_xh := hs₁.mono (Set.Icc_subset_Icc_right hxh.2.le)
    have hs₂_xh := hs₂.mono (Set.Icc_subset_Icc_right hxh.2.le)
    exact ((hD1.mul hs₁_xh).add (hD2.mul hs₂_xh)).add
      (continuousOn_const.mul
        (((hS3.mul hs₁_xh).congr fun y hy ↦ by
          dsimp only [Pi.mul_apply]
          rw [physKernel_eq_skFactor hsk3 hxh.1 hy.1]; ring).add
         ((hS4.mul hs₂_xh).congr fun y hy ↦ by
          dsimp only [Pi.mul_apply]
          rw [physKernel_eq_skFactor hsk4 hxh.1 hy.1]; ring)))
  have ht_prim : Tendsto (fun ε : ℝ ↦ ∫ yh in (0 : ℝ)..ε, G yh) (𝓝[>] 0) (𝓝 0) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (hG_cont.intervalIntegrable_of_Icc (μ := volume) hxh.1.le)
      (by rw [Set.uIcc_of_le hxh.1.le]; exact ⟨le_rfl, hxh.1.le⟩)
    rw [Set.uIcc_of_le hxh.1.le] at hprim
    have h0 := (hprim 0 ⟨le_rfl, hxh.1.le⟩).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hxh.1))
    simpa [intervalIntegral.integral_same] using h0
  have hdiag : (1 / (2 * xh) + 2 * kernelXY lam xh xh - Real.exp (-2 * lam * xh) / (2 * xh)) =
      0 := by
    rw [kernelXY_diag lam hxh.1]; field_simp [hxh.1.ne']; ring
  have ht_rhs : Tendsto (fun ε : ℝ ↦
      (1 / (2 * xh) + 2 * kernelXY lam xh xh - Real.exp (-2 * lam * xh) / (2 * xh)) * (Φ xh).2 +
      (kernelXX lam xh ε * (Φ ε).1 - kernelXY lam xh ε * (Φ ε).2) +
      ∫ yh in (0 : ℝ)..ε, G yh) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [hdiag, zero_mul, zero_add]
    simpa using (hbd1.sub hbd2).add ht_prim
  have hev : (fun ε : ℝ ↦
      ((riemannSpatialOp Φ xh).1 - ∫ yh in ε..xh,
        (kernelXX lam xh yh * (riemannSpatialOp Φ yh).1 +
          kernelXY lam xh yh * (riemannSpatialOp Φ yh).2)) -
      deriv a xh - (Real.exp (-2 * lam * xh) / (2 * xh)) * b xh) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦
      (1 / (2 * xh) + 2 * kernelXY lam xh xh - Real.exp (-2 * lam * xh) / (2 * xh)) * (Φ xh).2 +
      (kernelXX lam xh ε * (Φ ε).1 - kernelXY lam xh ε * (Φ ε).2) +
      ∫ yh in (0 : ℝ)..ε, G yh := by
    refine Eventually.mono (Ioo_mem_nhdsGT hxh.1) fun ε hε ↦ ?_
    have hid := backstepTransformPointwise_identA_Ioc lam hΦ₁ hΦ₂ hΦ₁0 hΦ₂0 hε.1 hε.2 hxh.2
    have hG_eq : (∫ yh in (0 : ℝ)..ε,
        (deriv (fun t ↦ kernelXX lam t yh) xh * (Φ yh).1 +
          deriv (fun t ↦ kernelXY lam t yh) xh * (Φ yh).2 +
          (Real.exp (-2 * lam * xh) / (2 * xh)) *
            (kernelYX lam xh yh * (Φ yh).1 + kernelYY lam xh yh * (Φ yh).2))) =
        ∫ yh in (0 : ℝ)..ε, G yh := by
      refine intervalIntegral.integral_congr_Ioo_of_le hε.1.le fun yh hyh ↦ ?_
      have hd1 := kernel_derivX_eq_skFactorDerivX scaledK_contDiff_one.1 hsk1 hxh.1 hyh.1
      have hd2 := kernel_derivX_eq_skFactorDerivX scaledK_contDiff_one.2.1 hsk2 hxh.1 hyh.1
      dsimp only [G]
      rw [hd1, hd2]
      ring
    exact hid.trans (congrArg _ hG_eq)
  have h0 := tendsto_nhds_unique (ht_lhs.congr' hev) ht_rhs
  linarith

/-- Spatial derivatives (`HasDerivAt`) of `backstepTransformPointwise lam Φ` on `(0, 2)` and
exact pointwise spatial intertwining `A (𝒯_λ Φ) = λ (𝒯_λ Φ) + 𝒯_λ (A Φ)` (\eqref{eq:intermediate},
\eqref{eq:tgt}). -/
theorem hasDerivAt_backstepTransformPointwise (lam : ℝ) {Φ : ℝ → ℝ × ℝ}
    (hΦ₁c1 : ContDiffOn ℝ 1 (fun y ↦ (Φ y).1) (Set.Ioc (0 : ℝ) 2))
    (hΦ₂c1 : ContDiffOn ℝ 1 (fun y ↦ (Φ y).2) (Set.Ioc (0 : ℝ) 2))
    (hΦ₁0 : Tendsto (fun y ↦ √y * (Φ y).1) (𝓝[>] 0) (𝓝 0))
    (hΦ₂0 : Tendsto (fun y ↦ √y * (Φ y).2) (𝓝[>] 0) (𝓝 0))
    {xh : ℝ} (hxh : xh ∈ Set.Ioo (0 : ℝ) 2) :
    DifferentiableAt ℝ (fun x ↦ (backstepTransformPointwise lam Φ x).1) xh ∧
      DifferentiableAt ℝ (fun x ↦ (backstepTransformPointwise lam Φ x).2) xh := by
  obtain ⟨hsk1, hsk2, hsk3, hsk4⟩ := kernel_sk_eq_phys (lam := lam)
  have hΦ₁_at : DifferentiableAt ℝ (fun x ↦ (Φ x).1) xh :=
    ((hΦ₁c1.contDiffAt (mem_nhds_iff.mpr
      ⟨Set.Ioo 0 2, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hxh⟩)).differentiableAt one_ne_zero)
  have hΦ₂_at : DifferentiableAt ℝ (fun x ↦ (Φ x).2) xh :=
    ((hΦ₂c1.contDiffAt (mem_nhds_iff.mpr
      ⟨Set.Ioo 0 2, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hxh⟩)).differentiableAt one_ne_zero)
  have hi₁ := (hasDerivAt_volterraKernel_pair scaledK_contDiff_one.1 scaledK_contDiff_one.2.1
    hsk1 hsk2 hΦ₁c1.continuousOn hΦ₂c1.continuousOn hΦ₁0 hΦ₂0 hxh).differentiableAt
  have hi₂ := (hasDerivAt_volterraKernel_pair scaledK_contDiff_one.2.2.1 scaledK_contDiff_one.2.2.2
    hsk3 hsk4 hΦ₁c1.continuousOn hΦ₂c1.continuousOn hΦ₁0 hΦ₂0 hxh).differentiableAt
  have he₁ : DifferentiableAt ℝ (fun x ↦ Real.exp (lam * x)) xh :=
    ((Real.hasDerivAt_exp (lam * xh)).comp xh ((hasDerivAt_id xh).const_mul lam)).differentiableAt
  have he₂ : DifferentiableAt ℝ (fun x ↦ Real.exp (-lam * x)) xh :=
    ((Real.hasDerivAt_exp (-lam * xh)).comp xh
      ((hasDerivAt_id xh).const_mul (-lam))).differentiableAt
  exact ⟨he₁.mul (hΦ₁_at.sub hi₁), he₂.mul (hΦ₂_at.sub hi₂)⟩

/-- Spatial intertwining `riemannSpatialOp (𝒯_λ Φ) x̂ = λ (𝒯_λ Φ) x̂ + 𝒯_λ (riemannSpatialOp Φ) x̂`
for every `x̂ ∈ (0, 2)` (\eqref{eq:intermediate}, \eqref{eq:tgt}). -/
theorem backstepTransformPointwise_spatial_intertwining (lam : ℝ) {Φ : ℝ → ℝ × ℝ}
    (hΦ₁ : ContDiffOn ℝ 1 (fun y ↦ (Φ y).1) (Set.Ioc (0 : ℝ) 2))
    (hΦ₂ : ContDiffOn ℝ 1 (fun y ↦ (Φ y).2) (Set.Ioc (0 : ℝ) 2))
    (hΦ₁0 : Tendsto (fun y ↦ √y * (Φ y).1) (𝓝[>] 0) (𝓝 0))
    (hΦ₂0 : Tendsto (fun y ↦ √y * (Φ y).2) (𝓝[>] 0) (𝓝 0))
    (hA₁ : IntegrableOn (fun y ↦ √y * (riemannSpatialOp Φ y).1) (Set.Ioo (0 : ℝ) 2) volume)
    (hA₂ : IntegrableOn (fun y ↦ √y * (riemannSpatialOp Φ y).2) (Set.Ioo (0 : ℝ) 2) volume)
    {xh : ℝ} (hxh : xh ∈ Set.Ioo (0 : ℝ) 2) :
    riemannSpatialOp (backstepTransformPointwise lam Φ) xh =
      (lam * (backstepTransformPointwise lam Φ xh).1 +
          (backstepTransformPointwise lam (riemannSpatialOp Φ) xh).1,
        lam * (backstepTransformPointwise lam Φ xh).2 +
          (backstepTransformPointwise lam (riemannSpatialOp Φ) xh).2) := by
  obtain ⟨hsk1, hsk2, hsk3, hsk4⟩ := kernel_sk_eq_phys (lam := lam)
  let a : ℝ → ℝ := fun x ↦ (Φ x).1 - ∫ yh in (0 : ℝ)..x,
    kernelXX lam x yh * (Φ yh).1 + kernelXY lam x yh * (Φ yh).2
  let b : ℝ → ℝ := fun x ↦ (Φ x).2 - ∫ yh in (0 : ℝ)..x,
    kernelYX lam x yh * (Φ yh).1 + kernelYY lam x yh * (Φ yh).2
  have hΦ₁_at : DifferentiableAt ℝ (fun x ↦ (Φ x).1) xh :=
    ((hΦ₁.contDiffAt (mem_nhds_iff.mpr
      ⟨Set.Ioo 0 2, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hxh⟩)).differentiableAt one_ne_zero)
  have hΦ₂_at : DifferentiableAt ℝ (fun x ↦ (Φ x).2) xh :=
    ((hΦ₂.contDiffAt (mem_nhds_iff.mpr
      ⟨Set.Ioo 0 2, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hxh⟩)).differentiableAt one_ne_zero)
  have ha_diff : DifferentiableAt ℝ a xh :=
    hΦ₁_at.sub (hasDerivAt_volterraKernel_pair scaledK_contDiff_one.1 scaledK_contDiff_one.2.1
      hsk1 hsk2 hΦ₁.continuousOn hΦ₂.continuousOn hΦ₁0 hΦ₂0 hxh).differentiableAt
  have hb_diff : DifferentiableAt ℝ b xh :=
    hΦ₂_at.sub (hasDerivAt_volterraKernel_pair scaledK_contDiff_one.2.2.1
      scaledK_contDiff_one.2.2.2 hsk3 hsk4 hΦ₁.continuousOn hΦ₂.continuousOn hΦ₁0 hΦ₂0
      hxh).differentiableAt
  have he₁ : HasDerivAt (fun x ↦ Real.exp (lam * x)) (lam * Real.exp (lam * xh)) xh :=
    ((hasDerivAt_id xh).const_mul lam).exp.congr_deriv (by simp only [id_eq]; ring)
  have he₂ : HasDerivAt (fun x ↦ Real.exp (-lam * x)) (-lam * Real.exp (-lam * xh)) xh :=
    ((hasDerivAt_id xh).const_mul (-lam)).exp.congr_deriv (by simp only [id_eq]; ring)
  have hd_fst : deriv (fun x ↦ (backstepTransformPointwise lam Φ x).1) xh =
      lam * Real.exp (lam * xh) * a xh + Real.exp (lam * xh) * deriv a xh := by
    rw [show (fun x ↦ (backstepTransformPointwise lam Φ x).1) = fun x ↦ Real.exp (lam * x) * a x
        from rfl,
      deriv_fun_mul he₁.differentiableAt ha_diff, he₁.deriv]
  have hd_snd : deriv (fun x ↦ (backstepTransformPointwise lam Φ x).2) xh =
      -lam * Real.exp (-lam * xh) * b xh + Real.exp (-lam * xh) * deriv b xh := by
    rw [show (fun x ↦ (backstepTransformPointwise lam Φ x).2) = fun x ↦ Real.exp (-lam * x) * b x
        from rfl,
      deriv_fun_mul he₂.differentiableAt hb_diff, he₂.deriv]
  have ha_eq := volterraBracketA_spatial_eq lam hΦ₁ hΦ₂ hΦ₁0 hΦ₂0 hA₁ hA₂ hxh
  let Φrev : ℝ → ℝ × ℝ := fun y ↦ ((Φ y).2, (Φ y).1)
  have hArev₁ : IntegrableOn (fun y ↦ √y * (riemannSpatialOp Φrev y).1)
      (Set.Ioo (0 : ℝ) 2) volume :=
    (hA₂.neg).congr_fun (fun y _ ↦ by simp [riemannSpatialOp_def, Φrev]; ring) measurableSet_Ioo
  have hArev₂ : IntegrableOn (fun y ↦ √y * (riemannSpatialOp Φrev y).2)
      (Set.Ioo (0 : ℝ) 2) volume :=
    (hA₁.neg).congr_fun (fun y _ ↦ by simp [riemannSpatialOp_def, Φrev]; ring) measurableSet_Ioo
  have hb_eq_rev := volterraBracketA_spatial_eq (-lam) hΦ₂ hΦ₁ hΦ₂0 hΦ₁0 hArev₁ hArev₂ hxh
  dsimp only at hb_eq_rev
  have hb_congr : (fun x ↦ (Φrev x).1 - ∫ yh in (0 : ℝ)..x,
      kernelXX (-lam) x yh * (Φrev yh).1 + kernelXY (-lam) x yh * (Φrev yh).2) = b := by
    ext x
    dsimp only [Φrev, b]
    simp only [← kernelYY_eq_kernelXX_neg, ← kernelYX_eq_kernelXY_neg]
    congr 1; refine intervalIntegral.integral_congr fun yh _ ↦ by ring
  have hint_rev : (∫ yh in (0 : ℝ)..xh,
      kernelXX (-lam) xh yh * (riemannSpatialOp Φrev yh).1 +
        kernelXY (-lam) xh yh * (riemannSpatialOp Φrev yh).2) =
      -(∫ yh in (0 : ℝ)..xh,
        kernelYX lam xh yh * (riemannSpatialOp Φ yh).1 +
          kernelYY lam xh yh * (riemannSpatialOp Φ yh).2) := by
    have hneg : (∫ yh in (0 : ℝ)..xh,
        kernelXX (-lam) xh yh * (riemannSpatialOp Φrev yh).1 +
          kernelXY (-lam) xh yh * (riemannSpatialOp Φrev yh).2) =
        ∫ yh in (0 : ℝ)..xh, -(kernelYX lam xh yh * (riemannSpatialOp Φ yh).1 +
          kernelYY lam xh yh * (riemannSpatialOp Φ yh).2) := by
      refine intervalIntegral.integral_congr fun yh _ ↦ ?_
      simp only [riemannSpatialOp_def, Φrev, ← kernelYY_eq_kernelXX_neg,
        ← kernelYX_eq_kernelXY_neg]
      ring
    rw [hneg, intervalIntegral.integral_neg]
  have ha_rev_eq : ((Φrev xh).2 - ∫ yh in (0 : ℝ)..xh,
      kernelYX (-lam) xh yh * (Φrev yh).1 + kernelYY (-lam) xh yh * (Φrev yh).2) = a xh := by
    dsimp only [Φrev, a]
    simp only [kernelYX_eq_kernelXY_neg, kernelYY_eq_kernelXX_neg, neg_neg]
    congr 1; refine intervalIntegral.integral_congr fun yh _ ↦ by ring
  rw [hb_congr, ha_rev_eq, hint_rev] at hb_eq_rev
  have hb_eq : deriv b xh + (Real.exp (2 * lam * xh) / (2 * xh)) * a xh =
      -(riemannSpatialOp Φ xh).2 + ∫ yh in (0 : ℝ)..xh,
        (kernelYX lam xh yh * (riemannSpatialOp Φ yh).1 +
          kernelYY lam xh yh * (riemannSpatialOp Φ yh).2) := by
    rw [riemannSpatialOp_def, show -2 * (-lam) * xh = 2 * lam * xh by ring] at hb_eq_rev
    dsimp only [Φrev] at hb_eq_rev
    rw [riemannSpatialOp_def]
    linarith [hb_eq_rev]
  have hexp1 : Real.exp (lam * xh) * Real.exp (-2 * lam * xh) = Real.exp (-lam * xh) := by
    rw [← Real.exp_add]; ring_nf
  have hexp2 : Real.exp (-lam * xh) * Real.exp (2 * lam * xh) = Real.exp (lam * xh) := by
    rw [← Real.exp_add]; ring_nf
  rw [riemannSpatialOp_def]
  ext1 <;> dsimp only
  · rw [hd_fst, volterraBracketA_eq, volterraBracketB_eq, backstepTransformPointwise_def]
    dsimp only
    calc lam * Real.exp (lam * xh) * a xh + Real.exp (lam * xh) * deriv a xh +
          Real.exp (-lam * xh) * b xh / (2 * xh)
        = lam * (Real.exp (lam * xh) * a xh) + Real.exp (lam * xh) *
            (deriv a xh + (Real.exp (-2 * lam * xh) / (2 * xh)) * b xh) := by
          rw [← hexp1]; ring
      _ = lam * (Real.exp (lam * xh) * a xh) + Real.exp (lam * xh) *
            ((riemannSpatialOp Φ xh).1 - ∫ yh in (0 : ℝ)..xh,
              kernelXX lam xh yh * (riemannSpatialOp Φ yh).1 +
              kernelXY lam xh yh * (riemannSpatialOp Φ yh).2) := by rw [ha_eq]
  · rw [hd_snd, volterraBracketA_eq, volterraBracketB_eq, backstepTransformPointwise_def]
    dsimp only
    calc -(-lam * Real.exp (-lam * xh) * b xh + Real.exp (-lam * xh) * deriv b xh) -
          Real.exp (lam * xh) * a xh / (2 * xh)
        = lam * (Real.exp (-lam * xh) * b xh) - Real.exp (-lam * xh) *
            (deriv b xh + (Real.exp (2 * lam * xh) / (2 * xh)) * a xh) := by
          rw [← hexp2]; ring
      _ = lam * (Real.exp (-lam * xh) * b xh) + Real.exp (-lam * xh) *
            ((riemannSpatialOp Φ xh).2 - ∫ yh in (0 : ℝ)..xh,
              kernelYX lam xh yh * (riemannSpatialOp Φ yh).1 +
              kernelYY lam xh yh * (riemannSpatialOp Φ yh).2) := by rw [hb_eq]; ring

/-- Time-evolution intertwining (\eqref{eq:intermediate}, \eqref{eq:tgt}): if $(\bar{\xi},
\bar{\eta})(\hat{x}, t)$ solves the plant Riemann system \eqref{eq:sys} on `(0, 2) × (0, T)`,
then $(\alpha, \beta) = \mathcal{T}_\lambda (\bar{\xi}, \bar{\eta})$ solves the target Riemann
system \eqref{eq:tgt}:
`α_t = α_{x̂} + β/(2 x̂) - λ α`, `β_t = -β_{x̂} - α/(2 x̂) - λ β`. -/
theorem backstepTransformPointwise_intertwining (lam : ℝ) {T : ℝ}
    {Φ Φt : ℝ → ℝ → ℝ × ℝ}
    (hΦ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (√q.1 * (Φ q.1 q.2).1, √q.1 * (Φ q.1 q.2).2))
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T))
    (hΦt_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (√q.1 * (Φt q.1 q.2).1, √q.1 * (Φt q.1 q.2).2))
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T))
    (hΦ_deriv_t : ∀ xh ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ (Φ xh s).1) (Φt xh t).1 t ∧
        HasDerivAt (fun s ↦ (Φ xh s).2) (Φt xh t).2 t)
    (hΦ_t0 : ∀ xh ∈ Set.Icc (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ √xh * (Φ xh s).1) (√xh * (Φt xh t).1) t ∧
        HasDerivAt (fun s ↦ √xh * (Φ xh s).2) (√xh * (Φt xh t).2) t)
    (hΦ_c1 : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ContDiffOn ℝ 1 (fun xh ↦ (Φ xh t).1) (Set.Ioc (0 : ℝ) 2) ∧
      ContDiffOn ℝ 1 (fun xh ↦ (Φ xh t).2) (Set.Ioc (0 : ℝ) 2))
    (hΦ_tip : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      Tendsto (fun y ↦ √y * (Φ y t).1) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun y ↦ √y * (Φ y t).2) (𝓝[>] 0) (𝓝 0))
    (hpde : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ xh ∈ Set.Ioo (0 : ℝ) 2,
      (Φt xh t).1 = (riemannSpatialOp (fun y ↦ Φ y t) xh).1 ∧
      (Φt xh t).2 = (riemannSpatialOp (fun y ↦ Φ y t) xh).2)
    (hA_int : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      IntegrableOn (fun y ↦ √y * (riemannSpatialOp (fun z ↦ Φ z t) y).1)
        (Set.Ioo (0 : ℝ) 2) volume ∧
      IntegrableOn (fun y ↦ √y * (riemannSpatialOp (fun z ↦ Φ z t) y).2)
        (Set.Ioo (0 : ℝ) 2) volume)
    {xh t : ℝ} (hxh : xh ∈ Set.Ioo (0 : ℝ) 2) (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    let TΦ : ℝ → ℝ → ℝ × ℝ := fun y s ↦ backstepTransformPointwise lam (fun z ↦ Φ z s) y
    HasDerivAt (fun s ↦ (TΦ xh s).1)
      (deriv (fun y ↦ (TΦ y t).1) xh + (TΦ xh t).2 / (2 * xh) - lam * (TΦ xh t).1) t ∧
    HasDerivAt (fun s ↦ (TΦ xh s).2)
      (-deriv (fun y ↦ (TΦ y t).2) xh - (TΦ xh t).1 / (2 * xh) - lam * (TΦ xh t).2) t := by
  intro TΦ
  obtain ⟨hsk1, hsk2, hsk3, hsk4⟩ := kernel_sk_eq_phys (lam := lam)
  have hint_t : ∀ {sk₁ sk₂ K₁ K₂ : ℝ → ℝ → ℝ},
      ContDiff ℝ 1 (Function.uncurry sk₁) → ContDiff ℝ 1 (Function.uncurry sk₂) →
      (∀ x y, 0 < x → 0 ≤ y → K₁ x y = √(y / x) / x * sk₁ (lam * x) (y / x)) →
      (∀ x y, 0 < x → 0 ≤ y → K₂ x y = √(y / x) / x * sk₂ (lam * x) (y / x)) →
      HasDerivAt
        (fun s ↦ ∫ y in (0 : ℝ)..xh, K₁ xh y * (Φ y s).1 + K₂ xh y * (Φ y s).2)
        (∫ y in (0 : ℝ)..xh, K₁ xh y * (Φt y t).1 + K₂ xh y * (Φt y t).2) t :=
    fun {sk₁ sk₂ K₁ K₂} hcd₁ hcd₂ hK₁ hK₂ ↦ by
      obtain ⟨η, hη, hη_sub⟩ : ∃ η > 0, Set.Icc (t - η) (t + η) ⊆ Set.Ioo (0 : ℝ) T :=
        ⟨min t (T - t) / 2, div_pos (lt_min ht.1 (sub_pos.mpr ht.2)) zero_lt_two,
          fun s hs ↦ ⟨by linarith [hs.1, ht.1, min_le_left t (T - t)],
            by linarith [hs.2, ht.2, min_le_right t (T - t)]⟩⟩
      have hrect : Set.Icc (0 : ℝ) xh ×ˢ Set.Icc (t - η) (t + η) ⊆
          Set.Icc (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T :=
        Set.prod_mono (Set.Icc_subset_Icc_right hxh.2.le) hη_sub
      have hS₁ : ContinuousOn (fun y ↦ skFactor lam sk₁ xh y) (Set.Icc (0 : ℝ) xh) :=
        (continuousOn_skFactor hcd₁ hxh.1).comp (continuousOn_const.prodMk continuousOn_id)
          fun y hy ↦ ⟨⟨le_rfl, hxh.2.le⟩, ⟨hy.1, hy.2.trans hxh.2.le⟩⟩
      have hS₂ : ContinuousOn (fun y ↦ skFactor lam sk₂ xh y) (Set.Icc (0 : ℝ) xh) :=
        (continuousOn_skFactor hcd₂ hxh.1).comp (continuousOn_const.prodMk continuousOn_id)
          fun y hy ↦ ⟨⟨le_rfl, hxh.2.le⟩, ⟨hy.1, hy.2.trans hxh.2.le⟩⟩
      let F : ℝ → ℝ → ℝ := fun y s ↦
        skFactor lam sk₁ xh y * (√y * (Φ y s).1) + skFactor lam sk₂ xh y * (√y * (Φ y s).2)
      let Ft : ℝ → ℝ → ℝ := fun y s ↦
        skFactor lam sk₁ xh y * (√y * (Φt y s).1) + skFactor lam sk₂ xh y * (√y * (Φt y s).2)
      let R := Set.Icc (0 : ℝ) xh ×ˢ Set.Icc (t - η) (t + η)
      have hRfst : Set.MapsTo Prod.fst R (Set.Icc (0 : ℝ) xh) :=
        fun (q : ℝ × ℝ) (hq : q ∈ R) ↦ hq.1
      have hF : ContinuousOn (Function.uncurry F) R :=
        ((hS₁.comp continuousOn_fst hRfst).mul
          (continuous_fst.comp_continuousOn (hΦ_cont.mono hrect))).add
          ((hS₂.comp continuousOn_fst hRfst).mul
            (continuous_snd.comp_continuousOn (hΦ_cont.mono hrect)))
      have hFt : ContinuousOn (Function.uncurry Ft) R :=
        ((hS₁.comp continuousOn_fst hRfst).mul
          (continuous_fst.comp_continuousOn (hΦt_cont.mono hrect))).add
          ((hS₂.comp continuousOn_fst hRfst).mul
            (continuous_snd.comp_continuousOn (hΦt_cont.mono hrect)))
      have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
        (A := 0) (B := xh) (a := 0) (s := fun _ ↦ xh) hη hF hFt
        (fun y hy s hs ↦
          (((hΦ_t0 y ⟨hy.1, hy.2.trans hxh.2.le⟩ s (hη_sub hs)).1.const_mul _).add
           ((hΦ_t0 y ⟨hy.1, hy.2.trans hxh.2.le⟩ s (hη_sub hs)).2.const_mul _)))
        ⟨le_rfl, hxh.1.le⟩ (Filter.eventually_of_mem univ_mem fun _ _ ↦ ⟨hxh.1.le, le_rfl⟩)
        (hasDerivAt_const t xh)
      rw [mul_zero, zero_add] at hleib
      have hcongr_F : ∀ s, (∫ y in (0 : ℝ)..xh, F y s) =
          ∫ y in (0 : ℝ)..xh, K₁ xh y * (Φ y s).1 + K₂ xh y * (Φ y s).2 := fun s ↦
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le hxh.1.le] at hy
          dsimp [F]
          rw [physKernel_eq_skFactor hK₁ hxh.1 hy.1, physKernel_eq_skFactor hK₂ hxh.1 hy.1]
          ring
      have hcongr_Ft : (∫ y in (0 : ℝ)..xh, Ft y t) =
          ∫ y in (0 : ℝ)..xh, K₁ xh y * (Φt y t).1 + K₂ xh y * (Φt y t).2 :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le hxh.1.le] at hy
          dsimp [Ft]
          rw [physKernel_eq_skFactor hK₁ hxh.1 hy.1, physKernel_eq_skFactor hK₂ hxh.1 hy.1]
          ring
      simpa only [hcongr_F, hcongr_Ft] using hleib
  have h1 := hint_t scaledK_contDiff_one.1 scaledK_contDiff_one.2.1 hsk1 hsk2
  have h2 := hint_t scaledK_contDiff_one.2.2.1 scaledK_contDiff_one.2.2.2 hsk3 hsk4
  have hsi := backstepTransformPointwise_spatial_intertwining lam (hΦ_c1 t ht).1 (hΦ_c1 t ht).2
    (hΦ_tip t ht).1 (hΦ_tip t ht).2 (hA_int t ht).1 (hA_int t ht).2 hxh
  have hsi1 := congrArg Prod.fst hsi
  have hsi2 := congrArg Prod.snd hsi
  rw [riemannSpatialOp_def] at hsi1 hsi2
  dsimp only at hsi1 hsi2
  have hcongr1 : (∫ y in (0 : ℝ)..xh,
      kernelXX lam xh y * (Φt y t).1 + kernelXY lam xh y * (Φt y t).2) =
      ∫ y in (0 : ℝ)..xh,
        kernelXX lam xh y * (riemannSpatialOp (fun z ↦ Φ z t) y).1 +
        kernelXY lam xh y * (riemannSpatialOp (fun z ↦ Φ z t) y).2 :=
    intervalIntegral.integral_congr_Ioo_of_le hxh.1.le fun y hy ↦ by
      have hy02 : y ∈ Set.Ioo (0 : ℝ) 2 := ⟨hy.1, hy.2.trans hxh.2⟩
      rw [(hpde t ht y hy02).1, (hpde t ht y hy02).2]
  have hcongr2 : (∫ y in (0 : ℝ)..xh,
      kernelYX lam xh y * (Φt y t).1 + kernelYY lam xh y * (Φt y t).2) =
      ∫ y in (0 : ℝ)..xh,
        kernelYX lam xh y * (riemannSpatialOp (fun z ↦ Φ z t) y).1 +
        kernelYY lam xh y * (riemannSpatialOp (fun z ↦ Φ z t) y).2 :=
    intervalIntegral.integral_congr_Ioo_of_le hxh.1.le fun y hy ↦ by
      have hy02 : y ∈ Set.Ioo (0 : ℝ) 2 := ⟨hy.1, hy.2.trans hxh.2⟩
      rw [(hpde t ht y hy02).1, (hpde t ht y hy02).2]
  constructor
  · have hd := ((hΦ_deriv_t xh hxh t ht).1.sub h1).const_mul (Real.exp (lam * xh))
    refine hd.congr_deriv ?_
    rw [(hpde t ht xh hxh).1, hcongr1]
    have hT1 : (backstepTransformPointwise lam (riemannSpatialOp fun z ↦ Φ z t) xh).1 =
        Real.exp (lam * xh) * ((riemannSpatialOp (fun z ↦ Φ z t) xh).1 -
          ∫ yh in (0 : ℝ)..xh, kernelXX lam xh yh * (riemannSpatialOp (fun z ↦ Φ z t) yh).1 +
            kernelXY lam xh yh * (riemannSpatialOp (fun z ↦ Φ z t) yh).2) := rfl
    change Real.exp (lam * xh) * ((riemannSpatialOp (fun z ↦ Φ z t) xh).1 - _) = _
    rw [← hT1]
    dsimp only [TΦ]
    linarith [hsi1]
  · have hd := ((hΦ_deriv_t xh hxh t ht).2.sub h2).const_mul (Real.exp (-lam * xh))
    refine hd.congr_deriv ?_
    rw [(hpde t ht xh hxh).2, hcongr2]
    have hT2 : (backstepTransformPointwise lam (riemannSpatialOp fun z ↦ Φ z t) xh).2 =
        Real.exp (-lam * xh) * ((riemannSpatialOp (fun z ↦ Φ z t) xh).2 -
          ∫ yh in (0 : ℝ)..xh, kernelYX lam xh yh * (riemannSpatialOp (fun z ↦ Φ z t) yh).1 +
            kernelYY lam xh yh * (riemannSpatialOp (fun z ↦ Φ z t) yh).2) := rfl
    change Real.exp (-lam * xh) * ((riemannSpatialOp (fun z ↦ Φ z t) xh).2 - _) = _
    rw [← hT2]
    dsimp only [TΦ]
    linarith [hsi2]

/-! ### Section 2: Figure 1 Port Passivity and Target Lyapunov Decay
(`fig:blocks`, `eq:tgtdecay`) -/

/-- Port passivity identities for Figure 1 (`\label{fig:blocks}`, `\label{eq:tgtbcode}`):
under the boundary controller \eqref{eq:tgtbcode} relating `α₂ = α(2, t)`, `β₂ = β(2, t)`,
`σ = σ(t)`, and `σ' = σ̇(t)`:
1. The transport boundary flux equals `σ * (α₂ - β₂)`.
2. The `σ` block satisfies `(σ * σ' + λ * σ²) / c₀ = -σ * (α₂ - β₂)` (passivity supply).
3. The two port supply terms cancel: `(α₂² - β₂²) + (σ * σ' + λ * σ²) / c₀ = 0`. -/
theorem fig_blocks_passivity (c₀ lam α₂ β₂ σ σ' : ℝ)
    (hc₀ : c₀ ≠ 0)
    (hσ_ode : σ' + (lam + c₀) * σ = 2 * c₀ * β₂)
    (hα_bc : α₂ = σ - β₂) :
    α₂ ^ 2 - β₂ ^ 2 = σ * (α₂ - β₂) ∧
      (σ * σ' + lam * σ ^ 2) / c₀ = -σ * (α₂ - β₂) ∧
      (α₂ ^ 2 - β₂ ^ 2) + (σ * σ' + lam * σ ^ 2) / c₀ = 0 := by
  have h1 : α₂ ^ 2 - β₂ ^ 2 = σ * (α₂ - β₂) := by rw [hα_bc]; ring
  have h2 : (σ * σ' + lam * σ ^ 2) / c₀ = -σ * (α₂ - β₂) := by
    have hdiff : σ' + lam * σ = -c₀ * (α₂ - β₂) := by rw [hα_bc]; linarith
    calc (σ * σ' + lam * σ ^ 2) / c₀ = σ * (σ' + lam * σ) / c₀ := by ring
      _ = σ * (-c₀ * (α₂ - β₂)) / c₀ := by rw [hdiff]
      _ = -σ * (α₂ - β₂) := by field_simp [hc₀]
  exact ⟨h1, h2, by linarith⟩

/-- Target Lyapunov identity \eqref{eq:tgtdecay}: for any solution `(α, β, σ)` of the target
system \eqref{eq:tgt}--\eqref{eq:tgtbcode} vanishing at `x̂ = 0`,
`\frac{d}{dt} [∫₀² (α² + β²) dx̂ + σ²/(2 c₀)] = -2λ [∫₀² (α² + β²) dx̂ + σ²/(2 c₀)]`. -/
theorem tgt_lyapunov_decay {c₀ lam T : ℝ} (hc₀ : c₀ ≠ 0)
    {α β αt βt : ℝ → ℝ → ℝ} {σ σt : ℝ → ℝ}
    (hα_cont : ContinuousOn (Function.uncurry α) (Set.Icc (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T))
    (hβ_cont : ContinuousOn (Function.uncurry β) (Set.Icc (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T))
    (hαt_cont : ContinuousOn (Function.uncurry αt) (Set.Icc (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T))
    (hβt_cont : ContinuousOn (Function.uncurry βt) (Set.Icc (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T))
    (hα_c1 : ∀ t ∈ Set.Ioo (0 : ℝ) T, ContDiffOn ℝ 1 (fun xh ↦ α xh t) (Set.Ioc (0 : ℝ) 2))
    (hβ_c1 : ∀ t ∈ Set.Ioo (0 : ℝ) T, ContDiffOn ℝ 1 (fun xh ↦ β xh t) (Set.Ioc (0 : ℝ) 2))
    (hα_tip : ∀ t ∈ Set.Ioo (0 : ℝ) T, α 0 t = 0)
    (hβ_tip : ∀ t ∈ Set.Ioo (0 : ℝ) T, β 0 t = 0)
    (h_dt : ∀ xh ∈ Set.Icc (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ α xh s) (αt xh t) t ∧ HasDerivAt (fun s ↦ β xh s) (βt xh t) t)
    (hσ_dt : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt σ (σt t) t)
    (htgt : ∀ xh ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      αt xh t = deriv (fun y ↦ α y t) xh + β xh t / (2 * xh) - lam * α xh t ∧
      βt xh t = -deriv (fun y ↦ β y t) xh - α xh t / (2 * xh) - lam * β xh t)
    (hbc : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      σt t + (lam + c₀) * σ t = 2 * c₀ * β 2 t ∧ α 2 t = σ t - β 2 t)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s ↦ (∫ xh in (0 : ℝ)..2, α xh s ^ 2 + β xh s ^ 2) + σ s ^ 2 / (2 * c₀))
      (-2 * lam * ((∫ xh in (0 : ℝ)..2, α xh t ^ 2 + β xh t ^ 2) + σ t ^ 2 / (2 * c₀))) t := by
  obtain ⟨η, hη, hη_sub⟩ : ∃ η > 0, Set.Icc (t - η) (t + η) ⊆ Set.Ioo (0 : ℝ) T :=
    ⟨min t (T - t) / 2, div_pos (lt_min ht.1 (sub_pos.mpr ht.2)) zero_lt_two,
      fun s hs ↦ ⟨by linarith [hs.1, ht.1, min_le_left t (T - t)],
        by linarith [hs.2, ht.2, min_le_right t (T - t)]⟩⟩
  have hrect : Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (t - η) (t + η) ⊆
      Set.Icc (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T := Set.prod_mono_right hη_sub
  let E : ℝ → ℝ → ℝ := fun xh s ↦ α xh s ^ 2 + β xh s ^ 2
  let Et : ℝ → ℝ → ℝ := fun xh s ↦ 2 * α xh s * αt xh s + 2 * β xh s * βt xh s
  have hE_cont : ContinuousOn (Function.uncurry E) (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (t - η) (t + η)) :=
    ((hα_cont.mono hrect).pow 2).add ((hβ_cont.mono hrect).pow 2)
  have hEt_cont : ContinuousOn (Function.uncurry Et)
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (t - η) (t + η)) :=
    ((continuousOn_const.mul (hα_cont.mono hrect)).mul (hαt_cont.mono hrect)).add
      ((continuousOn_const.mul (hβ_cont.mono hrect)).mul (hβt_cont.mono hrect))
  have h_leib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (A := 0) (B := 2) (a := 0) (s := fun _ ↦ 2) hη hE_cont hEt_cont
    (fun xh hx s hs ↦ by
      obtain ⟨hda, hdb⟩ := h_dt xh hx s (hη_sub hs)
      exact ((hda.pow 2).add (hdb.pow 2)).congr_deriv (by dsimp [Et]; ring))
    ⟨le_rfl, zero_le_two⟩ (Filter.eventually_of_mem univ_mem fun _ _ ↦ ⟨zero_le_two, le_rfl⟩)
    (hasDerivAt_const t (2 : ℝ))
  rw [mul_zero, zero_add] at h_leib
  let dα : ℝ → ℝ := derivWithin (fun y ↦ α y t) (Set.Ioc (0 : ℝ) 2)
  let dβ : ℝ → ℝ := derivWithin (fun y ↦ β y t) (Set.Ioc (0 : ℝ) 2)
  have hflux : (∫ xh in (0 : ℝ)..2, Et xh t) =
      (α 2 t ^ 2 - β 2 t ^ 2) - 2 * lam * ∫ xh in (0 : ℝ)..2, α xh t ^ 2 + β xh t ^ 2 := by
    have hε_eq : ∀ ε ∈ Set.Ioo (0 : ℝ) 2,
        (∫ xh in ε..2, Et xh t) = (α 2 t ^ 2 - β 2 t ^ 2) - (α ε t ^ 2 - β ε t ^ 2) -
          2 * lam * ∫ xh in ε..2, α xh t ^ 2 + β xh t ^ 2 := fun ε hε ↦ by
      have hIcc : Set.Icc ε 2 ⊆ Set.Ioc (0 : ℝ) 2 := fun y hy ↦ ⟨lt_of_lt_of_le hε.1 hy.1, hy.2⟩
      have hα_s := hα_c1 t ht
      have hβ_s := hβ_c1 t ht
      have hdα_c : ContinuousOn dα (Set.Icc ε 2) :=
        (hα_s.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 2) le_rfl).mono hIcc
      have hdβ_c : ContinuousOn dβ (Set.Icc ε 2) :=
        (hβ_s.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 2) le_rfl).mono hIcc
      have hα_c : ContinuousOn (fun y ↦ α y t) (Set.Icc ε 2) := hα_s.continuousOn.mono hIcc
      have hβ_c : ContinuousOn (fun y ↦ β y t) (Set.Icc ε 2) := hβ_s.continuousOn.mono hIcc
      have hftc : (∫ xh in ε..2, (2 * α xh t * dα xh - 2 * β xh t * dβ xh)) =
          (α 2 t ^ 2 - β 2 t ^ 2) - (α ε t ^ 2 - β ε t ^ 2) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
          ((hα_c.pow 2).sub (hβ_c.pow 2)) (fun y hy ↦ ?_)
          (((continuousOn_const.mul hα_c).mul hdα_c).sub
            ((continuousOn_const.mul hβ_c).mul hdβ_c) |>.intervalIntegrable_of_Icc hε.2.le)
        have hy02 : y ∈ Set.Ioo (0 : ℝ) 2 := ⟨lt_trans hε.1 hy.1, hy.2⟩
        have hIoc : Set.Ioc (0 : ℝ) 2 ∈ 𝓝 y :=
          mem_nhds_iff.mpr ⟨Set.Ioo 0 2, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hy02⟩
        have hdα_at : HasDerivAt (fun z ↦ α z t) (dα y) y :=
          (hα_s.differentiableOn one_ne_zero y
            (Set.Ioo_subset_Ioc_self hy02)).hasDerivWithinAt.hasDerivAt hIoc
        have hdβ_at : HasDerivAt (fun z ↦ β z t) (dβ y) y :=
          (hβ_s.differentiableOn one_ne_zero y
            (Set.Ioo_subset_Ioc_self hy02)).hasDerivWithinAt.hasDerivAt hIoc
        exact ((hdα_at.pow 2).sub (hdβ_at.pow 2)).congr_deriv (by ring)
      have hint_E : IntervalIntegrable (fun xh ↦ α xh t ^ 2 + β xh t ^ 2) volume ε 2 :=
        ((hα_c.pow 2).add (hβ_c.pow 2)).intervalIntegrable_of_Icc hε.2.le
      have hint_F : IntervalIntegrable
          (fun xh ↦ 2 * α xh t * dα xh - 2 * β xh t * dβ xh) volume ε 2 :=
        (((continuousOn_const.mul hα_c).mul hdα_c).sub
          ((continuousOn_const.mul hβ_c).mul hdβ_c)).intervalIntegrable_of_Icc hε.2.le
      have hcongr : (∫ xh in ε..2, Et xh t) =
          ∫ xh in ε..2, (2 * α xh t * dα xh - 2 * β xh t * dβ xh -
            2 * lam * (α xh t ^ 2 + β xh t ^ 2)) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hε.2.le fun xh hxh ↦ ?_
        have hxh02 : xh ∈ Set.Ioo (0 : ℝ) 2 := ⟨lt_trans hε.1 hxh.1, hxh.2⟩
        have hIoc : Set.Ioc (0 : ℝ) 2 ∈ 𝓝 xh :=
          mem_nhds_iff.mpr ⟨Set.Ioo 0 2, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hxh02⟩
        have hd1 : dα xh = deriv (fun y ↦ α y t) xh := derivWithin_of_mem_nhds hIoc
        have hd2 : dβ xh = deriv (fun y ↦ β y t) xh := derivWithin_of_mem_nhds hIoc
        obtain ⟨h1, h2⟩ := htgt xh hxh02 t ht
        dsimp only [Et]
        rw [h1, h2, ← hd1, ← hd2]
        field_simp [hxh02.1.ne']; ring
      rw [hcongr, intervalIntegral.integral_sub hint_F (hint_E.const_mul (2 * lam)),
        intervalIntegral.integral_const_mul, hftc]
    have hEt_int : IntegrableOn (fun xh ↦ Et xh t) (Set.Ioo (0 : ℝ) 2) volume :=
      (hEt_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun xh hx ↦ ⟨hx, ⟨by linarith [hη], by linarith [hη]⟩⟩).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hE_int : IntegrableOn (fun xh ↦ α xh t ^ 2 + β xh t ^ 2) (Set.Ioo (0 : ℝ) 2) volume :=
      (hE_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun xh hx ↦ ⟨hx, ⟨by linarith [hη], by linarith [hη]⟩⟩).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hlim_l : Tendsto (fun ε : ℝ ↦ ∫ xh in ε..2, Et xh t) (𝓝[>] 0)
        (𝓝 (∫ xh in (0 : ℝ)..2, Et xh t)) :=
      tendsto_intervalIntegral_left_zero zero_lt_two hEt_int
    have hα_zero : Tendsto (fun ε : ℝ ↦ α ε t) (𝓝[>] 0) (𝓝 0) := by
      have hc0 := (hα_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun ε (hε : ε ∈ Set.Icc (0 : ℝ) 2) ↦ ⟨hε, ht⟩) 0 ⟨le_rfl, zero_le_two⟩
      change Tendsto (fun x ↦ α x t) (𝓝[Set.Icc (0 : ℝ) 2] 0) (𝓝 (α 0 t)) at hc0
      rw [hα_tip t ht] at hc0
      exact hc0.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_two))
    have hβ_zero : Tendsto (fun ε : ℝ ↦ β ε t) (𝓝[>] 0) (𝓝 0) := by
      have hc0 := (hβ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun ε (hε : ε ∈ Set.Icc (0 : ℝ) 2) ↦ ⟨hε, ht⟩) 0 ⟨le_rfl, zero_le_two⟩
      change Tendsto (fun x ↦ β x t) (𝓝[Set.Icc (0 : ℝ) 2] 0) (𝓝 (β 0 t)) at hc0
      rw [hβ_tip t ht] at hc0
      exact hc0.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_two))
    have hlim_r : Tendsto (fun ε : ℝ ↦
        (α 2 t ^ 2 - β 2 t ^ 2) - (α ε t ^ 2 - β ε t ^ 2) -
          2 * lam * ∫ xh in ε..2, α xh t ^ 2 + β xh t ^ 2) (𝓝[>] 0)
        (𝓝 ((α 2 t ^ 2 - β 2 t ^ 2) - 2 * lam * ∫ xh in (0 : ℝ)..2, α xh t ^ 2 + β xh t ^ 2)) := by
      simpa using (tendsto_const_nhds.sub ((hα_zero.pow 2).sub (hβ_zero.pow 2))).sub
        (tendsto_const_nhds.mul (tendsto_intervalIntegral_left_zero zero_lt_two hE_int))
    exact tendsto_nhds_unique (hlim_l.congr' (Eventually.mono (Ioo_mem_nhdsGT zero_lt_two) hε_eq))
      hlim_r
  have hσ_term : HasDerivAt (fun s ↦ σ s ^ 2 / (2 * c₀)) (σ t * σt t / c₀) t := by
    refine (((hσ_dt t ht).pow 2).div_const (2 * c₀)).congr_deriv ?_
    field_simp [hc₀]; ring
  have hpass := (fig_blocks_passivity c₀ lam (α 2 t) (β 2 t) (σ t) (σt t) hc₀
    (hbc t ht).1 (hbc t ht).2).2.2
  refine (h_leib.add hσ_term).congr_deriv ?_
  rw [hflux]
  calc (α 2 t ^ 2 - β 2 t ^ 2 - 2 * lam * ∫ xh in (0 : ℝ)..2, α xh t ^ 2 + β xh t ^ 2) +
        σ t * σt t / c₀
      = -2 * lam * ((∫ xh in (0 : ℝ)..2, α xh t ^ 2 + β xh t ^ 2) + σ t ^ 2 / (2 * c₀)) +
          ((α 2 t ^ 2 - β 2 t ^ 2) + (σ t * σt t + lam * σ t ^ 2) / c₀) := by
        field_simp [hc₀]; ring
    _ = -2 * lam * ((∫ xh in (0 : ℝ)..2, α xh t ^ 2 + β xh t ^ 2) + σ t ^ 2 / (2 * c₀)) := by
        rw [hpass, add_zero]

/-- Integrated exponential decay from \eqref{eq:tgtdecay}: if the target Lyapunov energy
$V(t) = \int_0^2 (\alpha^2 + \beta^2)\,d\hat{x} + \sigma^2 / (2 c_0)$ satisfies
$V'(t) = -2\lambda V(t)$ on $[0, \infty)$, then $V(t) = e^{-2\lambda t} V(0)$ for all $t \ge 0$. -/
theorem tgt_lyapunov_eq_exp {lam : ℝ} {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ici (0 : ℝ)))
    (hV_deriv : ∀ t > 0, HasDerivAt V (-2 * lam * V t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    V t = Real.exp (-2 * lam * t) * V 0 := by
  let W : ℝ → ℝ := fun s ↦ Real.exp (2 * lam * s) * V s
  have hW_cont : ContinuousOn W (Set.Ici (0 : ℝ)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hV_cont
  have hW_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), deriv W s = 0 := fun s (hs : 0 < s) ↦ by
    have he : HasDerivAt (fun r ↦ Real.exp (2 * lam * r)) (2 * lam * Real.exp (2 * lam * s)) s :=
      ((hasDerivAt_id s).const_mul (2 * lam)).exp.congr_deriv (by simp only [id_eq]; ring)
    have hW : HasDerivAt W
        (2 * lam * Real.exp (2 * lam * s) * V s + Real.exp (2 * lam * s) * (-2 * lam * V s))
        s := he.mul (hV_deriv s hs)
    rw [hW.deriv]; ring
  have hdiff : ∀ s ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ W s := fun s hs ↦ by
    have he : HasDerivAt (fun r ↦ Real.exp (2 * lam * r)) (2 * lam * Real.exp (2 * lam * s)) s :=
      ((hasDerivAt_id s).const_mul (2 * lam)).exp.congr_deriv (by simp only [id_eq]; ring)
    exact (he.mul (hV_deriv s hs)).differentiableAt
  have hconst : W t = W 0 := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rfl
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope W ht_pos
        (hW_cont.mono fun s hs ↦ hs.1) fun s hs ↦ (hdiff s hs.1).differentiableWithinAt
      rw [hW_deriv c hc.1] at hslope
      have hsub := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')
      linarith
  dsimp only [W] at hconst
  rw [mul_zero, Real.exp_zero, one_mul] at hconst
  calc V t = Real.exp (-2 * lam * t) * (Real.exp (2 * lam * t) * V t) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_mul]
    _ = Real.exp (-2 * lam * t) * V 0 := by rw [hconst]

/-! ### Section 3: Rapid Stabilization Feedback Law (`eq:omegat1`, `eq:tgtbc`, `eq:rapidfb`) -/

/-- Rapid stabilization trolley feedback law \eqref{eq:rapidfb}:
`u_x(1) = (1 / cosh(2λ)) * (-c₀ Ψ - λ Ω - u_t(1) sinh(2λ) + (e^{2λ} I₁ + e^{-2λ} I₂) / √2)`. -/
@[expose] def rapidFeedbackLaw (c₀ lam psi1 omega1 ut1 I1 I2 : ℝ) : ℝ :=
  (-c₀ * psi1 - lam * omega1 - ut1 * Real.sinh (2 * lam) +
    (Real.exp (2 * lam) * I1 + Real.exp (-2 * lam) * I2) / √2) / Real.cosh (2 * lam)

theorem rapidFeedbackLaw_def (c₀ lam psi1 omega1 ut1 I1 I2 : ℝ) :
    rapidFeedbackLaw c₀ lam psi1 omega1 ut1 I1 I2 =
      (-c₀ * psi1 - lam * omega1 - ut1 * Real.sinh (2 * lam) +
        (Real.exp (2 * lam) * I1 + Real.exp (-2 * lam) * I2) / √2) / Real.cosh (2 * lam) := rfl

/-- Trolley companion time-derivative identity \eqref{eq:omegat1}: evaluating
`ω_t(1) = targetCompanionFromRiemann 2 (𝒯_λ (riemannFromVelStrain u_x̂ u_t) 2)` gives
`cosh(2λ) u_x̂(2) + sinh(2λ) u_t(2) - (e^{2λ} I₁ + e^{-2λ} I₂) / √2`. -/
theorem targetCompanion_at_two_eq (lam : ℝ) (ux ut : ℝ → ℝ) :
    let Φ := riemannFromVelStrain ux ut
    targetCompanionFromRiemann 2
        (backstepTransformPointwise lam Φ 2).1
        (backstepTransformPointwise lam Φ 2).2 =
      Real.cosh (2 * lam) * ux 2 + Real.sinh (2 * lam) * ut 2 -
        (Real.exp (2 * lam) * riemannFeedbackI1 lam ux ut +
          Real.exp (-2 * lam) * riemannFeedbackI2 lam ux ut) / √2 := by
  intro Φ
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hI1 : (∫ yh in (0 : ℝ)..2, kernelXX lam 2 yh * (Φ yh).1 + kernelXY lam 2 yh * (Φ yh).2) =
      riemannFeedbackI1 lam ux ut := rfl
  have hI2 : (∫ yh in (0 : ℝ)..2, kernelYX lam 2 yh * (Φ yh).1 + kernelYY lam 2 yh * (Φ yh).2) =
      riemannFeedbackI2 lam ux ut := rfl
  rw [targetCompanionFromRiemann_def, backstepTransformPointwise_def, hI1, hI2]
  dsimp only [Φ]
  rw [riemannFromVelStrain_apply, Real.cosh_eq, Real.sinh_eq, neg_mul,
    show lam * 2 = 2 * lam by ring, show -(2 * lam) = -2 * lam by ring]
  field_simp [hs2]; ring

/-- Equivalence between the target spring boundary condition \eqref{eq:tgtbc}
`ω_t(1) + λ ω(1) + c₀ ψ(1) = 0` and the rapid feedback law \eqref{eq:rapidfb}. -/
theorem rapidFeedbackLaw_iff_targetBC (c₀ lam psi1 omega1 ux1 ut1 I1 I2 : ℝ) :
    (Real.cosh (2 * lam) * ux1 + Real.sinh (2 * lam) * ut1 -
        (Real.exp (2 * lam) * I1 + Real.exp (-2 * lam) * I2) / √2) +
        lam * omega1 + c₀ * psi1 = 0 ↔
      ux1 = rapidFeedbackLaw c₀ lam psi1 omega1 ut1 I1 I2 := by
  have hch : Real.cosh (2 * lam) ≠ 0 := (Real.cosh_pos _).ne'
  rw [rapidFeedbackLaw_def, eq_div_iff hch]
  constructor <;> intro h <;> linarith

/-- Explicit distributed-gain representation of `rapidFeedbackLaw` via `gainVelTrue` and
`gainStrainTrue` (`integral_trueGains_eq_rapidfb`), exhibiting the collocated mismatched
impedance `-tanh(2λ) u_t(1)` of Remark `rem:impedance`. -/
theorem rapidFeedbackLaw_eq_integral_gains (c₀ lam psi1 omega1 : ℝ) {y v : ℝ → ℝ}
    (hy : ContinuousOn y (Set.Icc (0 : ℝ) 1)) (hv : ContinuousOn v (Set.Icc (0 : ℝ) 1)) :
    rapidFeedbackLaw c₀ lam psi1 omega1 (v 1)
        (riemannFeedbackI1 lam (fun yh ↦ y (xFromXh yh)) (fun yh ↦ v (xFromXh yh)))
        (riemannFeedbackI2 lam (fun yh ↦ y (xFromXh yh)) (fun yh ↦ v (xFromXh yh))) =
      -(c₀ / Real.cosh (2 * lam)) * psi1 - (lam / Real.cosh (2 * lam)) * omega1 -
        Real.tanh (2 * lam) * v 1 +
        ∫ x in (0 : ℝ)..1, gainVelTrue lam x * v x + gainStrainTrue lam x * (y x / √x) := by
  rw [integral_trueGains_eq_rapidfb lam y v hy hv, rapidFeedbackLaw_def, Real.tanh_eq_sinh_div_cosh]
  have hch : Real.cosh (2 * lam) ≠ 0 := (Real.cosh_pos _).ne'
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hch, hs2]

/-- Bounded linear trolley kernel functional $I_1(u, u_t)$ of \eqref{eq:Idefa} acting on
`ChainStateSpace c₀ hc₀`. -/
@[expose] def trolleyStateI1 (c₀ : ℝ) (hc₀ : 0 < c₀) (lam : ℝ) :
    ChainStateSpace c₀ hc₀ →L[ℝ] ℝ :=
  (trolleyI1 lam).comp
    (riemannL2Equiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ L2Chain L2Chain).symm.toContinuousLinearMap.comp
        (((chainVGrad c₀ hc₀).comp (WithLp.fstL 2 ℝ (ChainV c₀ hc₀) L2Chain)).prod
          (WithLp.sndL 2 ℝ (ChainV c₀ hc₀) L2Chain))))

/-- Bounded linear trolley kernel functional $I_2(u, u_t)$ of \eqref{eq:Idefa} acting on
`ChainStateSpace c₀ hc₀`. -/
@[expose] def trolleyStateI2 (c₀ : ℝ) (hc₀ : 0 < c₀) (lam : ℝ) :
    ChainStateSpace c₀ hc₀ →L[ℝ] ℝ :=
  (trolleyI2 lam).comp
    (riemannL2Equiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ L2Chain L2Chain).symm.toContinuousLinearMap.comp
        (((chainVGrad c₀ hc₀).comp (WithLp.fstL 2 ℝ (ChainV c₀ hc₀) L2Chain)).prod
          (WithLp.sndL 2 ℝ (ChainV c₀ hc₀) L2Chain))))

@[simp] theorem trolleyStateI1_apply (c₀ : ℝ) (hc₀ : 0 < c₀) (lam : ℝ)
    (z : ChainStateSpace c₀ hc₀) :
    trolleyStateI1 c₀ hc₀ lam z =
      trolleyI1 lam (riemannL2Equiv (WithLp.toLp 2 (chainVGrad c₀ hc₀ z.fst, z.snd))) := rfl

@[simp] theorem trolleyStateI2_apply (c₀ : ℝ) (hc₀ : 0 < c₀) (lam : ℝ)
    (z : ChainStateSpace c₀ hc₀) :
    trolleyStateI2 c₀ hc₀ lam z =
      trolleyI2 lam (riemannL2Equiv (WithLp.toLp 2 (chainVGrad c₀ hc₀ z.fst, z.snd))) := rfl

end Papers.arxiv_2609_14947
