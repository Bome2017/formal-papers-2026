module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Behjoo, "The Risk-Sensitive
   Schrödinger Bridge: Is Not a KL Projection", arXiv:2609.27250 (v1),
   https://arxiv.org/abs/2609.27250v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27250.GaussianRiccati
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gaussian Shooting Bijections, Point-Mass Limits, and Precision Curvature

Formalizes the shooting-map analysis of Hamidreza Behjoo, *The Risk-Sensitive Schrödinger Bridge
Is Not a KL Projection* (`arXiv:2609.27250v1`): Lemma 2 (`lem:value-pm`), the finite-$\varepsilon$
Brownian bridge-value limit, Remark 2 (`rem:shoot-wp`), and the factor-language second derivative
$D''(0) = \frac{2\theta}{3(1-\theta)^2}$.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_27250

/-! ### Shared helpers for parametric interval integrals and monotone bijections -/

private lemma continuousOn_intervalIntegral_Ioi {F : ℝ → ℝ → ℝ} {c : ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ioi c ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun a : ℝ ↦ ∫ τ in (0 : ℝ)..1, F a τ) (Ioi c) := fun a₀ ha₀ ↦ by
  refine (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_).continuousWithinAt
  set r : ℝ := (a₀ - c) / 2 with hr_def
  have hr : 0 < r := half_pos (sub_pos.mpr ha₀)
  have hsub : Icc (a₀ - r) (a₀ + r) ⊆ Ioi c := fun a ha ↦ by change c < a; linarith [ha.1, hr_def]
  have hFK := hF.mono (prod_mono hsub Subset.rfl)
  rcases Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hFK)
    (ε / 2) (half_pos hε) with ⟨δ, hδ, hbound⟩
  refine ⟨min r δ, lt_min hr hδ, fun a ha ↦ ?_⟩
  have ha_mem : a ∈ Icc (a₀ - r) (a₀ + r) := by
    have hlt := ha.trans_le (min_le_left r δ); rw [Real.dist_eq, abs_lt] at hlt
    exact ⟨by linarith, by linarith⟩
  have ha₀_mem : a₀ ∈ Icc (a₀ - r) (a₀ + r) := ⟨by linarith, by linarith⟩
  have hint : ∀ x ∈ Icc (a₀ - r) (a₀ + r), IntervalIntegrable (F x) volume 0 1 := fun x hx ↦
    (hFK.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hτ ↦ ⟨hx, hτ⟩).intervalIntegrable_of_Icc zero_le_one
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint a ha_mem) (hint a₀ ha₀_mem)]
  have hle : ‖∫ τ in (0 : ℝ)..1, (F a τ - F a₀ τ)‖ ≤ (ε / 2) * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      rw [uIoc_of_le zero_le_one] at hτ; have hτ' := Ioc_subset_Icc_self hτ
      have hdist : dist (a, τ) (a₀, τ) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact ha.trans_le (min_le_right r δ)
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hbound (a, τ) ⟨ha_mem, hτ'⟩ (a₀, τ) ⟨ha₀_mem, hτ'⟩ hdist).le
  rw [Real.norm_eq_abs] at hle; simp only [sub_zero, abs_one, mul_one] at hle
  exact hle.trans_lt (half_lt_self hε)

private lemma bijOn_Ioi_Ioi_of_strictAntiOn {f : ℝ → ℝ} {c : ℝ}
    (hcont : ContinuousOn f (Ioi c)) (hanti : StrictAntiOn f (Ioi c))
    (hpos : ∀ x ∈ Ioi c, 0 < f x) (hleft : Tendsto f (𝓝[>] c) atTop)
    (hright : Tendsto f atTop (𝓝 0)) : BijOn f (Ioi c) (Ioi (0 : ℝ)) := by
  refine ⟨hpos, hanti.injOn, fun y hy ↦ ?_⟩
  have hev1 : ∀ᶠ x in 𝓝[>] c, x ∈ Ioi c ∧ y < f x :=
    Filter.Eventually.and self_mem_nhdsWithin (hleft.eventually (eventually_gt_atTop y))
  rcases hev1.exists with ⟨x₁, hx₁c, hyx₁⟩
  rcases ((eventually_gt_atTop x₁).and (hright.eventually (Iio_mem_nhds hy))).exists
    with ⟨x₂, hx₁₂, hfx₂y⟩
  have hsub : Icc x₁ x₂ ⊆ Ioi c := fun x hx ↦ hx₁c.trans_le hx.1
  rcases intermediate_value_Icc' hx₁₂.le (hcont.mono hsub) ⟨hfx₂y.le, hyx₁.le⟩ with ⟨x, hx, rfl⟩
  exact ⟨x, hsub hx, rfl⟩

private lemma one_add_mul_pos_Ioi {a τ : ℝ} (ha : -1 < a) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < 1 + a * τ := by
  rcases le_or_gt 0 a with h | h
  · linarith [mul_nonneg h hτ.1]
  · linarith [mul_le_mul_of_nonpos_left hτ.2 h.le]

private lemma continuousOn_integral_one_add_mul_rpow (p : ℝ) :
    ContinuousOn (fun a₁ : ℝ ↦ ∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ p) (Ioi (-1 : ℝ)) :=
  continuousOn_intervalIntegral_Ioi
    ((continuous_const.add (continuous_fst.mul continuous_snd)).continuousOn.rpow_const
      fun _ hq ↦ Or.inl (one_add_mul_pos_Ioi hq.1 hq.2).ne')

private lemma tendsto_rpow_neg_atTop_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun u : ℝ ↦ u ^ (-q)) (𝓝[>] 0) atTop := by
  have hc : Tendsto (fun u : ℝ ↦ u ^ q) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [Real.zero_rpow hq.ne'] using
      ((Real.continuous_rpow_const hq.le).continuousAt (x := (0 : ℝ))).tendsto
  have hpow : Tendsto (fun u : ℝ ↦ u ^ q) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with u hu; exact Real.rpow_pos_of_pos hu q)
  refine (tendsto_inv_nhdsGT_zero.comp hpow).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Function.comp_apply, Real.rpow_neg hu.le]

/-! ### Section 1: Lemma 2 (`lem:value-pm`) — Point-mass shooting bijection and value -/

/-- Continuity of the point-mass shooting map on $(-1, \infty)$ for $0 < \alpha < 2$. -/
theorem continuousOn_pmShootingMap {α : ℝ} (_hα : 0 < α) (_hα2 : α < 2) :
    ContinuousOn (pmShootingMap α) (Ioi (-1 : ℝ)) := by
  have heq : pmShootingMap α = fun a₁ ↦ ∫ τ in (0 : ℝ)..1, (1 + a₁ * τ) ^ (-(2 / α)) := by
    ext a₁; exact pmShootingMap_apply α a₁
  rw [heq]; exact continuousOn_integral_one_add_mul_rpow _

/-- Boundary divergence of `pmShootingMap` as $a_1 \downarrow -1$ for $0 < \alpha < 2$. -/
theorem tendsto_pmShootingMap_atTop_nhdsGT_neg_one {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    Tendsto (pmShootingMap α) (𝓝[>] (-1 : ℝ)) atTop := by
  set q : ℝ := 2 / α - 1 with hq_def
  have hq : 0 < q := by have : 1 < 2 / α := (one_lt_div hα).mpr hα2; linarith
  have hshift : Tendsto (fun a₁ : ℝ ↦ 1 + a₁) (𝓝[>] (-1 : ℝ)) (𝓝[>] 0) := by
    have ht : Tendsto (fun a₁ : ℝ ↦ 1 + a₁) (𝓝 (-1 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun a₁ : ℝ ↦ 1 + a₁) := by fun_prop
      simpa using (hc.continuousAt (x := (-1 : ℝ))).tendsto
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ht.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with a₁ ha₁
          change 0 < 1 + a₁; linarith [mem_Ioi.mp ha₁])
  have hnum := ((tendsto_rpow_neg_atTop_nhdsGT_zero hq).comp hshift).atTop_add
    (tendsto_const_nhds (x := (-1 : ℝ)))
  have hden : Tendsto (fun a₁ : ℝ ↦ ((-a₁) * q)⁻¹) (𝓝[>] (-1 : ℝ)) (𝓝 q⁻¹) := by
    have hc : ContinuousAt (fun a₁ : ℝ ↦ ((-a₁) * q)⁻¹) (-1 : ℝ) :=
      ((continuous_neg.mul continuous_const).continuousAt).inv₀ (by simpa using hq.ne')
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
  refine (Tendsto.atTop_mul_pos (inv_pos.mpr hq) hnum hden).congr' ?_
  have hev : ∀ᶠ a₁ : ℝ in 𝓝[>] (-1 : ℝ), a₁ ∈ Ioi (-1 : ℝ) ∧ a₁ < 0 :=
    Filter.Eventually.and self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
  filter_upwards [hev] with a₁ ⟨ha₁, ha₀⟩
  rw [pmShootingMap_eq_div hα.ne' hα2.ne ha₁ ha₀.ne, div_eq_mul_inv,
    show 1 - 2 / α = -q by rw [hq_def]; ring, show (-a₁) * q = a₁ * (-q) by ring]
  simp only [Function.comp_apply, sub_eq_add_neg]

/-- Decay of `pmShootingMap` to $0$ as $a_1 \to +\infty$ for $0 < \alpha < 2$. -/
theorem tendsto_pmShootingMap_zero_atTop {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    Tendsto (pmShootingMap α) atTop (𝓝 0) := by
  set q : ℝ := 2 / α - 1 with hq_def
  have hq : 0 < q := by have : 1 < 2 / α := (one_lt_div hα).mpr hα2; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_const hq))
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with a₁ ha₁
        exact (pmShootingMap_pos α (by linarith)).le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a₁ ha₁
  dsimp only [Function.comp_apply, id_eq]
  rw [pmShootingMap_eq_div hα.ne' hα2.ne (by linarith) ha₁.ne',
    show a₁ * (1 - 2 / α) = -(a₁ * q) by rw [hq_def]; ring, div_neg, ← neg_div, neg_sub, ← one_div]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.rpow_pos_of_pos (by linarith : 0 < 1 + a₁) (1 - 2 / α)]) (mul_pos ha₁ hq).le

/-- **Lemma 2 (bijection of the point-mass shooting map)**: for $0 < \alpha < 2$,
`pmShootingMap α` is a strictly decreasing bijection from $(-1, \infty)$ onto $(0, \infty)$. -/
theorem bijOn_pmShootingMap {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    BijOn (pmShootingMap α) (Ioi (-1 : ℝ)) (Ioi (0 : ℝ)) :=
  bijOn_Ioi_Ioi_of_strictAntiOn (continuousOn_pmShootingMap hα hα2)
    (strictAntiOn_pmShootingMap hα) (fun _ ha₁ ↦ pmShootingMap_pos α ha₁)
    (tendsto_pmShootingMap_atTop_nhdsGT_neg_one hα hα2)
    (tendsto_pmShootingMap_zero_atTop hα hα2)

/-- Inverse of the point-mass shooting map $s^2 \mapsto a_1(s^2)$ on $(0, \infty)$. -/
noncomputable def pmShootingInv (α sSq : ℝ) : ℝ :=
  Function.invFunOn (pmShootingMap α) (Ioi (-1 : ℝ)) sSq

/-- Definitional equality for `pmShootingInv`. -/
lemma pmShootingInv_def (α sSq : ℝ) :
    pmShootingInv α sSq = Function.invFunOn (pmShootingMap α) (Ioi (-1 : ℝ)) sSq := by rfl

/-- For $0 < \alpha < 2$ and $s^2 > 0$, the shooting root $a_1(s^2)$ lies in $(-1, \infty)$. -/
theorem pmShootingInv_gt_neg_one {α sSq : ℝ} (hα : 0 < α) (hα2 : α < 2) (hsSq : 0 < sSq) :
    -1 < pmShootingInv α sSq :=
  Function.invFunOn_mem ((bijOn_pmShootingMap hα hα2).surjOn hsSq)

/-- Right-inverse identity: `pmShootingMap α (pmShootingInv α sSq) = sSq`. -/
theorem pmShootingMap_pmShootingInv {α sSq : ℝ} (hα : 0 < α) (hα2 : α < 2) (hsSq : 0 < sSq) :
    pmShootingMap α (pmShootingInv α sSq) = sSq :=
  Function.invFunOn_eq ((bijOn_pmShootingMap hα hα2).surjOn hsSq)

/-- Left-inverse identity: `pmShootingInv α (pmShootingMap α a₁) = a₁`. -/
theorem pmShootingInv_pmShootingMap {α a₁ : ℝ} (hα : 0 < α) (hα2 : α < 2) (ha₁ : -1 < a₁) :
    pmShootingInv α (pmShootingMap α a₁) = a₁ := by
  have hs := pmShootingMap_pos α ha₁
  exact (strictAntiOn_pmShootingMap hα).injOn (pmShootingInv_gt_neg_one hα hα2 hs) ha₁
    (pmShootingMap_pmShootingInv hα hα2 hs)

/-- At unit variance $s^2 = 1$, the shooting root is $a_1(1) = 0$. -/
theorem pmShootingInv_one {α : ℝ} (hα : 0 < α) (hα2 : α < 2) : pmShootingInv α 1 = 0 := by
  rw [← pmShootingMap_zero_right α, pmShootingInv_pmShootingMap hα hα2 (by norm_num)]

/-- The inverse point-mass shooting map $s^2 \mapsto a_1(s^2)$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_pmShootingInv {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    StrictAntiOn (pmShootingInv α) (Ioi (0 : ℝ)) := by
  intro s₁ hs₁ s₂ hs₂ hs
  by_contra hle; push Not at hle
  have hmap := (strictAntiOn_pmShootingMap hα).antitoneOn
    (pmShootingInv_gt_neg_one hα hα2 hs₁) (pmShootingInv_gt_neg_one hα hα2 hs₂) hle
  rw [pmShootingMap_pmShootingInv hα hα2 hs₁, pmShootingMap_pmShootingInv hα hα2 hs₂] at hmap
  linarith

/-- Continuity of the inverse point-mass shooting map at every $s^2 > 0$. -/
theorem continuousAt_pmShootingInv {α sSq : ℝ} (hα : 0 < α) (hα2 : α < 2) (hsSq : 0 < sSq) :
    ContinuousAt (pmShootingInv α) sSq := by
  set a₀ : ℝ := pmShootingInv α sSq
  have ha₀ : -1 < a₀ := pmShootingInv_gt_neg_one hα hα2 hsSq
  have hmap₀ : pmShootingMap α a₀ = sSq := pmShootingMap_pmShootingInv hα hα2 hsSq
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  set δ : ℝ := min ε ((a₀ + 1) / 2)
  have hδ : 0 < δ := lt_min hε (half_pos (by linarith))
  have ha_lo : -1 < a₀ - δ := by linarith [min_le_right ε ((a₀ + 1) / 2)]
  have ha_hi : -1 < a₀ + δ := by linarith
  set s_lo : ℝ := pmShootingMap α (a₀ + δ); set s_hi : ℝ := pmShootingMap α (a₀ - δ)
  have hs_lo_pos : 0 < s_lo := pmShootingMap_pos α ha_hi
  have hs_lo_lt : s_lo < sSq := hmap₀ ▸ strictAntiOn_pmShootingMap hα ha₀ ha_hi (by linarith)
  have hs_hi_gt : sSq < s_hi := hmap₀ ▸ strictAntiOn_pmShootingMap hα ha_lo ha₀ (by linarith)
  refine ⟨min (sSq - s_lo) (s_hi - sSq), lt_min (sub_pos.mpr hs_lo_lt) (sub_pos.mpr hs_hi_gt),
    fun s hs ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hs
  have hs_gt : s_lo < s := by linarith [min_le_left (sSq - s_lo) (s_hi - sSq)]
  have hs_lt : s < s_hi := by linarith [min_le_right (sSq - s_lo) (s_hi - sSq)]
  have hs_pos : 0 < s := hs_lo_pos.trans hs_gt
  have h1 := strictAntiOn_pmShootingInv hα hα2 hs_lo_pos hs_pos hs_gt
  have h2 := strictAntiOn_pmShootingInv hα hα2 hs_pos (hs_pos.trans hs_lt) hs_lt
  rw [pmShootingInv_pmShootingMap hα hα2 ha_hi] at h1
  rw [pmShootingInv_pmShootingMap hα hα2 ha_lo] at h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left ε ((a₀ + 1) / 2)], by linarith [min_le_left ε ((a₀ + 1) / 2)]⟩

/-- **Lemma 2 (derivative of the inverse shooting map at unit variance)**: for $0 < \alpha < 2$,
$\left.\frac{da_1}{ds^2}\right|_{s^2 = 1} = -\alpha$. -/
theorem hasDerivAt_pmShootingInv_one {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    HasDerivAt (pmShootingInv α) (-α) 1 := by
  have hderiv : HasDerivAt (pmShootingMap α) (-α⁻¹) (pmShootingInv α 1) := by
    rw [pmShootingInv_one hα hα2]; exact hasDerivAt_pmShootingMap_zero α
  have hinv := hderiv.of_local_left_inverse (continuousAt_pmShootingInv hα hα2 zero_lt_one)
    (neg_ne_zero.mpr (inv_ne_zero hα.ne'))
    (by filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
        exact pmShootingMap_pmShootingInv hα hα2 hs)
  rwa [inv_neg, inv_inv] at hinv

/-- Point-mass Gaussian bridge value $v_\theta(m, s^2)$ obtained by substituting the shooting
root $a_1(s^2)$ into `pmValueFromRoot`. -/
noncomputable def pmValue (θ m sSq : ℝ) : ℝ :=
  pmValueFromRoot θ m sSq (pmShootingInv (1 - θ) sSq)

/-- Definitional equality for `pmValue`. -/
lemma pmValue_def (θ m sSq : ℝ) :
    pmValue θ m sSq = pmValueFromRoot θ m sSq (pmShootingInv (1 - θ) sSq) := by rfl

/-- Pointwise evaluation of `pmValue`. -/
@[simp] lemma pmValue_apply (θ m sSq : ℝ) :
    pmValue θ m sSq = pmValueFromRoot θ m sSq (pmShootingInv (1 - θ) sSq) := by rfl

/-- At unit target variance $s^2 = 1$, $v_\theta(m, 1) = \frac{1 + \theta}{2} m^2$. -/
theorem pmValue_at_unit_variance {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (m : ℝ) :
    pmValue θ m 1 = (1 + θ) / 2 * m ^ 2 := by
  rw [pmValue_apply, pmShootingInv_one (by linarith) (by linarith),
    pmValueFromRoot_at_unit_variance]

/-- At the standard Gaussian target $\mathcal{N}(0, 1)$, $v_\theta(0, 1) = 0$. -/
theorem pmValue_zero_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : pmValue θ 0 1 = 0 := by
  rw [pmValue_at_unit_variance hθ0 hθ1]; norm_num

/-- **Lemma 2 (collapse at $\theta = 0$ to Gaussian KL divergence)**: for every $m \in \mathbb{R}$
and $s^2 > 0$, $v_0(m, s^2) = \frac{1}{2}(m^2 + s^2 - 1 - \log s^2) =
\mathrm{KL}(\mathcal{N}(m, s^2) \| \mathcal{N}(0, 1))$. -/
theorem pmValue_zero_eq_klDiv_gaussianReal (m : ℝ) {sSq : ℝ} (hsSq : 0 < sSq) :
    pmValue 0 m sSq = 2⁻¹ * (m ^ 2 + sSq - 1 - Real.log sSq) ∧
    pmValue 0 m sSq =
      (klDiv (gaussianReal m ⟨sSq, hsSq.le⟩) (gaussianReal 0 1)).toReal := by
  have hroot := pmShootingMap_one_root hsSq
  have hinv : pmShootingInv 1 sSq = sSq⁻¹ - 1 := by
    nth_rw 1 [← hroot.2]; exact pmShootingInv_pmShootingMap zero_lt_one one_lt_two hroot.1
  rw [pmValue_apply, sub_zero, hinv]; exact pmValueFromRoot_zero_eq_klDiv_gaussianReal m hsSq

/-- Vanishing of $\partial_{s^2} v_\theta(0, s^2)$ at $s^2 = 1$ for $0 \le \theta < 1$. -/
theorem hasDerivAt_pmValue_zero_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    HasDerivAt (fun sSq ↦ pmValue θ 0 sSq) 0 1 := by
  set α : ℝ := 1 - θ with hα_def
  have hα : 0 < α := by linarith
  have ha₁ : HasDerivAt (pmShootingInv α) (-α) 1 := hasDerivAt_pmShootingInv_one hα (by linarith)
  have ha₁_val : pmShootingInv α 1 = 0 := pmShootingInv_one hα (by linarith)
  have hlog : HasDerivAt (fun sSq : ℝ ↦ (2 * α)⁻¹ * Real.log (1 + pmShootingInv α sSq))
      ((2 * α)⁻¹ * (-α / (1 + 0))) 1 := by
    have h2 := ((by simpa using ha₁.const_add 1 :
      HasDerivAt (fun sSq : ℝ ↦ 1 + pmShootingInv α sSq) (-α) 1).log (by rw [ha₁_val]; norm_num))
    rw [ha₁_val] at h2; exact h2.const_mul (2 * α)⁻¹
  have hprod : HasDerivAt (fun sSq : ℝ ↦ pmShootingInv α sSq / (2 * α) * sSq)
      ((-α) / (2 * α) * 1 + 0 / (2 * α) * 1) 1 := by
    have hd := (ha₁.div_const (2 * α)).mul (hasDerivAt_id (1 : ℝ)); rwa [ha₁_val] at hd
  have hsub : HasDerivAt (fun sSq ↦ pmValue θ 0 sSq)
      ((2 * α)⁻¹ * (-α / (1 + 0)) - ((-α) / (2 * α) * 1 + 0 / (2 * α) * 1)) 1 := by
    convert hlog.sub hprod using 1
    ext sSq; simp only [pmValue_apply, pmValueFromRoot_apply, Pi.sub_apply, hα_def]; ring
  refine hsub.congr_deriv ?_; have hαne := hα.ne'; field_simp [hαne]; ring

/-! ### Section 2: Finite-$\varepsilon$ Brownian Gaussian shooting and bridge value limit -/

/-- Finite-initial-variance Brownian Gaussian shooting map
$\varepsilon (1 + a_1)^{-2/\alpha} + \int_0^1 (1 + a_1 \tau)^{-2/\alpha} \, d\tau$. -/
noncomputable def brownianEpsShootingMap (α ε a₁ : ℝ) : ℝ :=
  ε * (1 + a₁) ^ (-(2 / α)) + pmShootingMap α a₁

/-- Definitional equality for `brownianEpsShootingMap`. -/
lemma brownianEpsShootingMap_def (α ε a₁ : ℝ) :
    brownianEpsShootingMap α ε a₁ = ε * (1 + a₁) ^ (-(2 / α)) + pmShootingMap α a₁ := by rfl

/-- Pointwise evaluation of `brownianEpsShootingMap`. -/
@[simp] lemma brownianEpsShootingMap_apply (α ε a₁ : ℝ) :
    brownianEpsShootingMap α ε a₁ = ε * (1 + a₁) ^ (-(2 / α)) + pmShootingMap α a₁ := by rfl

/-- For $\alpha > 0$ and $\varepsilon \ge 0$, `brownianEpsShootingMap α ε` is strictly
decreasing on $(-1, \infty)$. -/
theorem strictAntiOn_brownianEpsShootingMap {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) :
    StrictAntiOn (brownianEpsShootingMap α ε) (Ioi (-1 : ℝ)) := fun a₁ ha₁ a₂ ha₂ ha ↦ by
  simp only [mem_Ioi] at ha₁ ha₂; simp only [brownianEpsShootingMap_apply]
  have h1 : (1 + a₂) ^ (-(2 / α)) ≤ (1 + a₁) ^ (-(2 / α)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
      (neg_nonpos.mpr (div_pos two_pos hα).le)
  linarith [mul_le_mul_of_nonneg_left h1 hε, strictAntiOn_pmShootingMap hα ha₁ ha₂ ha]

/-- For $0 < \alpha < 2$ and $\varepsilon \ge 0$, `brownianEpsShootingMap α ε` is a bijection
from $(-1, \infty)$ onto $(0, \infty)$. -/
theorem bijOn_brownianEpsShootingMap {α ε : ℝ} (hα : 0 < α) (hα2 : α < 2) (hε : 0 ≤ ε) :
    BijOn (brownianEpsShootingMap α ε) (Ioi (-1 : ℝ)) (Ioi (0 : ℝ)) := by
  have hfn : brownianEpsShootingMap α ε =
      fun a₁ ↦ ε * (1 + a₁) ^ (-(2 / α)) + pmShootingMap α a₁ := by
    ext a₁; exact brownianEpsShootingMap_apply α ε a₁
  have hnn : ∀ a₁ ∈ Ioi (-1 : ℝ), 0 ≤ ε * (1 + a₁) ^ (-(2 / α)) := fun a₁ ha₁ ↦
    mul_nonneg hε (Real.rpow_nonneg (by linarith [mem_Ioi.mp ha₁]) _)
  refine bijOn_Ioi_Ioi_of_strictAntiOn ?_ (strictAntiOn_brownianEpsShootingMap hα hε)
    (fun a₁ ha₁ ↦ by
      rw [brownianEpsShootingMap_apply]; linarith [hnn a₁ ha₁, pmShootingMap_pos α ha₁])
    (tendsto_atTop_mono' _
      (by
        filter_upwards [self_mem_nhdsWithin] with a₁ ha₁
        rw [brownianEpsShootingMap_apply]
        linarith [hnn a₁ ha₁])
      (tendsto_pmShootingMap_atTop_nhdsGT_neg_one hα hα2)) ?_
  · rw [hfn]
    exact ((continuousOn_const (c := ε)).mul
      ((continuous_const.add continuous_id).continuousOn.rpow_const fun a₁ ha₁ ↦
        Or.inl (by dsimp; linarith [mem_Ioi.mp ha₁]))).add (continuousOn_pmShootingMap hα hα2)
  · rw [hfn]
    have hterm : Tendsto (fun a₁ : ℝ ↦ ε * (1 + a₁) ^ (-(2 / α))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (div_pos two_pos hα)).comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul ε
    simpa using hterm.add (tendsto_pmShootingMap_zero_atTop hα hα2)

/-- Inverse of the finite-$\varepsilon$ Brownian shooting map on $(0, \infty)$. -/
noncomputable def brownianEpsShootingInv (α ε sSq : ℝ) : ℝ :=
  Function.invFunOn (brownianEpsShootingMap α ε) (Ioi (-1 : ℝ)) sSq

/-- Definitional equality for `brownianEpsShootingInv`. -/
lemma brownianEpsShootingInv_def (α ε sSq : ℝ) :
    brownianEpsShootingInv α ε sSq =
      Function.invFunOn (brownianEpsShootingMap α ε) (Ioi (-1 : ℝ)) sSq := by rfl

/-- For $0 < \alpha < 2$, $\varepsilon \ge 0$, and $s^2 > 0$, the finite-$\varepsilon$ shooting
root lies in $(-1, \infty)$. -/
theorem brownianEpsShootingInv_gt_neg_one {α ε sSq : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hε : 0 ≤ ε) (hsSq : 0 < sSq) :
    -1 < brownianEpsShootingInv α ε sSq :=
  Function.invFunOn_mem ((bijOn_brownianEpsShootingMap hα hα2 hε).surjOn hsSq)

/-- Right-inverse identity for `brownianEpsShootingInv`. -/
theorem brownianEpsShootingMap_brownianEpsShootingInv {α ε sSq : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hε : 0 ≤ ε) (hsSq : 0 < sSq) :
    brownianEpsShootingMap α ε (brownianEpsShootingInv α ε sSq) = sSq :=
  Function.invFunOn_eq ((bijOn_brownianEpsShootingMap hα hα2 hε).surjOn hsSq)

/-- At $\varepsilon = 0$, `brownianEpsShootingInv` coincides with `pmShootingInv`. -/
theorem brownianEpsShootingInv_zero (α sSq : ℝ) :
    brownianEpsShootingInv α 0 sSq = pmShootingInv α sSq := by
  have heq : brownianEpsShootingMap α 0 = pmShootingMap α := by
    ext a₁; simp [brownianEpsShootingMap_apply]
  rw [brownianEpsShootingInv_def, pmShootingInv_def, heq]

/-- Convergence of the finite-$\varepsilon$ shooting root to `pmShootingInv` as
$\varepsilon \downarrow 0$. -/
theorem tendsto_brownianEpsShootingInv_nhdsGT_zero {α sSq : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hsSq : 0 < sSq) :
    Tendsto (fun ε ↦ brownianEpsShootingInv α ε sSq) (𝓝[>] 0) (𝓝 (pmShootingInv α sSq)) := by
  set a₀ : ℝ := pmShootingInv α sSq
  have ha₀ : -1 < a₀ := pmShootingInv_gt_neg_one hα hα2 hsSq
  have hmap₀ : pmShootingMap α a₀ = sSq := pmShootingMap_pmShootingInv hα hα2 hsSq
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  set a_hi : ℝ := a₀ + δ
  have ha_hi : -1 < a_hi := by linarith
  have hgap : 0 < sSq - pmShootingMap α a_hi := by
    have hlt := strictAntiOn_pmShootingMap hα ha₀ ha_hi (by linarith); rw [hmap₀] at hlt; linarith
  have hpow : 0 < (1 + a_hi) ^ (-(2 / α)) := Real.rpow_pos_of_pos (by linarith) _
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε ∈ Ioi (0 : ℝ) ∧ ε < (sSq - pmShootingMap α a_hi) / (1 + a_hi) ^ (-(2 / α)) :=
    Filter.Eventually.and self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hgap hpow)))
  filter_upwards [hev] with ε ⟨hε, hε_lt⟩
  set a_ε : ℝ := brownianEpsShootingInv α ε sSq
  have ha_ε : -1 < a_ε := brownianEpsShootingInv_gt_neg_one hα hα2 hε.le hsSq
  have hmap_ε : brownianEpsShootingMap α ε a_ε = sSq :=
    brownianEpsShootingMap_brownianEpsShootingInv hα hα2 hε.le hsSq
  have ha₀_lt : a₀ < a_ε := by
    by_contra hle; push Not at hle
    have hle_map := (strictAntiOn_pmShootingMap hα).antitoneOn ha_ε ha₀ hle
    rw [hmap₀] at hle_map; rw [brownianEpsShootingMap_apply] at hmap_ε
    linarith [mul_pos hε (Real.rpow_pos_of_pos (by linarith : 0 < 1 + a_ε) (-(2 / α)))]
  have ha_ε_lt : a_ε < a_hi := by
    have hhi_lt : brownianEpsShootingMap α ε a_hi < brownianEpsShootingMap α ε a_ε := by
      rw [hmap_ε, brownianEpsShootingMap_apply]; linarith [(lt_div_iff₀ hpow).mp hε_lt]
    by_contra hle; push Not at hle
    linarith [(strictAntiOn_brownianEpsShootingMap hα hε.le).antitoneOn ha_hi ha_ε hle]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Finite-initial-variance Brownian Gaussian bridge value
$J_\theta(\mathcal{N}(0, \varepsilon) \to \mathcal{N}(m, s^2))$. -/
noncomputable def brownianGaussianBridgeValue (θ ε m sSq : ℝ) : ℝ :=
  let α := 1 - θ; let a₁ := brownianEpsShootingInv α ε sSq
  let a₀ := a₁ / (1 + a₁); let M := pmMeanIntegral α a₁
  let b₀ := α * m / (M * (1 + a₁))
  if θ = 0 then pmValueFromRoot 0 m sSq a₁ + ε * a₀ / 2
  else pmValueFromRoot θ m sSq a₁ - (2 * θ)⁻¹ * Real.log (1 - ε * θ * a₀ / α) +
    ε * θ * b₀ ^ 2 / (2 * α ^ 2 * (1 - ε * θ * a₀ / α))

/-- Definitional equality for `brownianGaussianBridgeValue`. -/
lemma brownianGaussianBridgeValue_def (θ ε m sSq : ℝ) :
    brownianGaussianBridgeValue θ ε m sSq =
      let α := 1 - θ; let a₁ := brownianEpsShootingInv α ε sSq
      let a₀ := a₁ / (1 + a₁); let M := pmMeanIntegral α a₁
      let b₀ := α * m / (M * (1 + a₁))
      if θ = 0 then pmValueFromRoot 0 m sSq a₁ + ε * a₀ / 2
      else pmValueFromRoot θ m sSq a₁ - (2 * θ)⁻¹ * Real.log (1 - ε * θ * a₀ / α) +
        ε * θ * b₀ ^ 2 / (2 * α ^ 2 * (1 - ε * θ * a₀ / α)) := by rfl

/-- At $\varepsilon = 0$, `brownianGaussianBridgeValue` agrees with `pmValue`. -/
theorem brownianGaussianBridgeValue_zero_eps {θ : ℝ} (_hθ0 : 0 ≤ θ) (_hθ1 : θ < 1) (m sSq : ℝ) :
    brownianGaussianBridgeValue θ 0 m sSq = pmValue θ m sSq := by
  rw [brownianGaussianBridgeValue_def]; dsimp only; rw [brownianEpsShootingInv_zero]
  split_ifs with hθ
  · subst hθ; simp [pmValue_apply]
  · simp [pmValue_apply]

/-- Continuity of the Brownian Gaussian bridge value down to $\varepsilon \downarrow 0$,
recovering `pmValue θ m sSq`. -/
theorem tendsto_brownianGaussianBridgeValue_nhdsGT_zero {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (m : ℝ) {sSq : ℝ} (hsSq : 0 < sSq) :
    Tendsto (fun ε ↦ brownianGaussianBridgeValue θ ε m sSq) (𝓝[>] 0) (𝓝 (pmValue θ m sSq)) := by
  set α : ℝ := 1 - θ with hα_def
  have hα : 0 < α := by linarith
  have hα2 : α < 2 := by linarith
  set a_lim : ℝ := pmShootingInv α sSq
  have ha_lim : -1 < a_lim := pmShootingInv_gt_neg_one hα hα2 hsSq
  have h1a : 0 < 1 + a_lim := by linarith
  let a₁ : ℝ → ℝ := fun ε ↦ brownianEpsShootingInv α ε sSq
  let a₀ : ℝ → ℝ := fun ε ↦ a₁ ε / (1 + a₁ ε)
  let M : ℝ → ℝ := fun ε ↦ pmMeanIntegral α (a₁ ε)
  let b₀ : ℝ → ℝ := fun ε ↦ α * m / (M ε * (1 + a₁ ε))
  have ha₁ : Tendsto a₁ (𝓝[>] 0) (𝓝 a_lim) := tendsto_brownianEpsShootingInv_nhdsGT_zero hα hα2 hsSq
  have hM : Tendsto M (𝓝[>] 0) (𝓝 (pmMeanIntegral α a_lim)) := by
    have : pmMeanIntegral α = fun x ↦ ∫ τ in (0 : ℝ)..1, (1 + x * τ) ^ (-(1 / α) - 1) := by
      ext x; exact pmMeanIntegral_apply α x
    exact (this ▸ (continuousOn_integral_one_add_mul_rpow _).continuousAt
      (Ioi_mem_nhds ha_lim)).tendsto.comp ha₁
  have hB : Tendsto (fun ε ↦ pmQuadIntegral (a₁ ε)) (𝓝[>] 0) (𝓝 (pmQuadIntegral a_lim)) := by
    have : pmQuadIntegral = fun x ↦ ∫ τ in (0 : ℝ)..1, (1 + x * τ) ^ (-2 : ℝ) := by
      ext x; exact pmQuadIntegral_apply x
    exact (this ▸ (continuousOn_integral_one_add_mul_rpow _).continuousAt
      (Ioi_mem_nhds ha_lim)).tendsto.comp ha₁
  have hM_pos : 0 < pmMeanIntegral α a_lim := pmMeanIntegral_pos α ha_lim
  have hval : Tendsto (fun ε ↦ pmValueFromRoot θ m sSq (a₁ ε)) (𝓝[>] 0) (𝓝 (pmValue θ m sSq)) := by
    rw [pmValue_apply]; simp only [pmValueFromRoot_apply]
    have hlog := ((tendsto_const_nhds.add ha₁).log h1a.ne').const_mul (2 * (1 - θ))⁻¹
    have hlin := (ha₁.div_const (2 * (1 - θ))).mul_const (m ^ 2 + sSq)
    have hm1 : Tendsto (fun ε ↦ m ^ 2 / M ε) (𝓝[>] 0) (𝓝 (m ^ 2 / pmMeanIntegral α a_lim)) :=
      tendsto_const_nhds.div hM hM_pos.ne'
    have hm2 := ((hB.const_mul (1 - θ)).div ((hM.pow 2).const_mul 2) (by positivity)).mul_const
      (m ^ 2)
    exact ((hlog.sub hlin).add hm1).sub hm2
  have ha₀ : Tendsto a₀ (𝓝[>] 0) (𝓝 (a_lim / (1 + a_lim))) :=
    ha₁.div (tendsto_const_nhds.add ha₁) h1a.ne'
  have hε : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  by_cases hθ : θ = 0
  · have hextra : Tendsto (fun ε ↦ ε * a₀ ε / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hε.mul ha₀).div_const 2
    have hfun : (fun ε ↦ brownianGaussianBridgeValue θ ε m sSq) =
        fun ε ↦ pmValueFromRoot 0 m sSq (a₁ ε) + ε * a₀ ε / 2 := by
      ext ε; rw [brownianGaussianBridgeValue_def]; simp only [hθ, ↓reduceIte, a₁, a₀, hα_def]
    rw [hfun, hθ, ← add_zero (pmValue 0 m sSq)]; exact (hθ ▸ hval).add hextra
  · have hb₀ : Tendsto b₀ (𝓝[>] 0) (𝓝 (α * m / (pmMeanIntegral α a_lim * (1 + a_lim)))) :=
      tendsto_const_nhds.div (hM.mul (tendsto_const_nhds.add ha₁)) (mul_pos hM_pos h1a).ne'
    have harg : Tendsto (fun ε ↦ 1 - ε * θ * a₀ ε / α) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (((hε.mul_const θ).mul ha₀).div_const α)
    have hlog_t : Tendsto (fun ε ↦ (2 * θ)⁻¹ * Real.log (1 - ε * θ * a₀ ε / α))
        (𝓝[>] 0) (𝓝 0) := by simpa using (harg.log one_ne_zero).const_mul (2 * θ)⁻¹
    have hquad_t : Tendsto (fun ε ↦ ε * θ * (b₀ ε) ^ 2 /
        (2 * α ^ 2 * (1 - ε * θ * a₀ ε / α))) (𝓝[>] 0) (𝓝 0) := by
      have hnum : Tendsto (fun ε ↦ ε * θ * (b₀ ε) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hε.mul_const θ).mul (hb₀.pow 2)
      have hden : Tendsto (fun ε ↦ 2 * α ^ 2 * (1 - ε * θ * a₀ ε / α))
          (𝓝[>] 0) (𝓝 (2 * α ^ 2)) := by simpa using harg.const_mul (2 * α ^ 2)
      have hd := hnum.div hden (by positivity); rw [zero_div] at hd; exact hd
    have hfun : (fun ε ↦ brownianGaussianBridgeValue θ ε m sSq) =
        fun ε ↦ pmValueFromRoot θ m sSq (a₁ ε) - (2 * θ)⁻¹ * Real.log (1 - ε * θ * a₀ ε / α) +
          ε * θ * (b₀ ε) ^ 2 / (2 * α ^ 2 * (1 - ε * θ * a₀ ε / α)) := by
      ext ε; rw [brownianGaussianBridgeValue_def]; simp only [hθ, ↓reduceIte, a₁, a₀, b₀, M, hα_def]
    rw [hfun]; simpa using (hval.sub hlog_t).add hquad_t

/-! ### Section 3: Remark 2 (`rem:shoot-wp`) — Hyperbolic Gaussian shooting bijection -/

/-- Lower positivity threshold $-\gamma \cosh \omega / \sinh \omega$ for the hyperbolic
Gaussian shooting parameter $a_1$. -/
noncomputable def hyperbolicThreshold (γ ω : ℝ) : ℝ := -γ * Real.cosh ω / Real.sinh ω

/-- Definitional equality for `hyperbolicThreshold`. -/
lemma hyperbolicThreshold_def (γ ω : ℝ) :
    hyperbolicThreshold γ ω = -γ * Real.cosh ω / Real.sinh ω := by rfl

/-- Pointwise evaluation of `hyperbolicThreshold`. -/
@[simp] lemma hyperbolicThreshold_apply (γ ω : ℝ) :
    hyperbolicThreshold γ ω = -γ * Real.cosh ω / Real.sinh ω := by rfl

/-- For $\gamma, \omega > 0$ and $a_1 > -\gamma \cosh \omega / \sinh \omega$, the hyperbolic
profile $g(\tau) = \gamma \cosh(\omega \tau) + a_1 \sinh(\omega \tau)$ is positive on $[0, 1]$. -/
theorem hyperbolicProfile_pos_of_gt_threshold {γ ω a₁ : ℝ}
    (hγ : 0 < γ) (hω : 0 < ω) (ha₁ : hyperbolicThreshold γ ω < a₁) :
    ∀ τ ∈ Icc (0 : ℝ) 1, 0 < hyperbolicProfile γ ω a₁ τ := by
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with rfl | hτpos
  · simpa using hγ
  · have hshω : 0 < Real.sinh ω := Real.sinh_pos_iff.mpr hω
    have hshτ : 0 < Real.sinh (ω * τ) := Real.sinh_pos_iff.mpr (mul_pos hω hτpos)
    rw [hyperbolicThreshold_apply, div_lt_iff₀ hshω] at ha₁
    have hsub : 0 ≤ Real.sinh (ω - ω * τ) := Real.sinh_nonneg_iff.mpr (by nlinarith [hτ.2])
    rw [Real.sinh_sub] at hsub
    have hmul : 0 < (γ * Real.cosh (ω * τ) + a₁ * Real.sinh (ω * τ)) * Real.sinh ω := by
      linarith [mul_lt_mul_of_pos_right ha₁ hshτ, mul_nonneg hγ.le hsub]
    rw [hyperbolicProfile_apply]; exact pos_of_mul_pos_left hmul hshω.le

private lemma continuous_hyperbolicProfile (γ ω : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ hyperbolicProfile γ ω p.1 p.2) := by
  have : (fun p : ℝ × ℝ ↦ hyperbolicProfile γ ω p.1 p.2) =
      fun p ↦ γ * Real.cosh (ω * p.2) + p.1 * Real.sinh (ω * p.2) := by
    ext p; exact hyperbolicProfile_apply γ ω p.1 p.2
  rw [this]
  exact (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_snd))).add
    (continuous_fst.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_snd)))

private lemma self_le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : MonotoneOn (Real.sinh - id) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (Real.continuous_sinh.sub continuous_id).continuousOn
      (Real.differentiable_sinh.sub differentiable_id).differentiableOn fun t _ ↦ by
        rw [((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).deriv]; linarith [Real.one_le_cosh t]
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [Pi.sub_apply, id_eq, Real.sinh_zero, sub_self] at hle; linarith

/-- **Remark 2 (well-posedness and surjectivity of the Gaussian shooting map)**: for
$0 < \alpha < 2$ and $\kappa, \gamma, \omega > 0$, `gaussianShootingMap α κ γ ω` is a strictly
decreasing bijection from $(-\gamma \cosh \omega / \sinh \omega, \infty)$ onto $(0, \infty)$. -/
theorem bijOn_gaussianShootingMap {α κ γ ω : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hκ : 0 < κ) (hγ : 0 < γ) (hω : 0 < ω) :
    BijOn (gaussianShootingMap α κ γ ω) (Ioi (hyperbolicThreshold γ ω)) (Ioi (0 : ℝ)) := by
  set thr : ℝ := hyperbolicThreshold γ ω with hthr_def
  have hshω : 0 < Real.sinh ω := Real.sinh_pos_iff.mpr hω
  have hγpow : 0 < γ ^ (2 / α) := Real.rpow_pos_of_pos hγ _
  have hneg : -(2 / α) < 0 := neg_neg_of_pos (div_pos two_pos hα)
  have hgp := continuous_hyperbolicProfile γ ω
  have hint_nn : ∀ a₁ ∈ Ioi thr,
      0 ≤ ∫ τ in (0 : ℝ)..1, (hyperbolicProfile γ ω a₁ τ) ^ (-(2 / α)) := fun a₁ ha₁ ↦
    intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦
      Real.rpow_nonneg (hyperbolicProfile_pos_of_gt_threshold hγ hω ha₁ τ hτ).le _
  have hcont : ContinuousOn (gaussianShootingMap α κ γ ω) (Ioi thr) := by
    have hfn : gaussianShootingMap α κ γ ω = fun a₁ ↦
        γ ^ (2 / α) * ((hyperbolicProfile γ ω a₁ 1) ^ (-(2 / α)) +
          κ * ∫ τ in (0 : ℝ)..1, (hyperbolicProfile γ ω a₁ τ) ^ (-(2 / α))) := by
      ext a₁; exact gaussianShootingMap_apply α κ γ ω a₁
    rw [hfn]
    refine (continuousOn_const (c := γ ^ (2 / α))).mul
      (((hgp.comp (continuous_id.prodMk continuous_const)).continuousOn.rpow_const fun a₁ ha₁ ↦
        Or.inl (hyperbolicProfile_pos_of_gt_threshold hγ hω ha₁ 1 ⟨zero_le_one, le_rfl⟩).ne').add
        ((continuousOn_const (c := κ)).mul (continuousOn_intervalIntegral_Ioi <|
          hgp.continuousOn.rpow_const fun p hp ↦
            Or.inl (hyperbolicProfile_pos_of_gt_threshold hγ hω hp.1 p.2 hp.2).ne')))
  have hanti : StrictAntiOn (gaussianShootingMap α κ γ ω) (Ioi thr) := fun a₁ ha₁ _ _ ha ↦
    gaussianShootingMap_lt_of_lt hα hκ hγ hω ha (hyperbolicProfile_pos_of_gt_threshold hγ hω ha₁)
  have hpos : ∀ a₁ ∈ Ioi thr, 0 < gaussianShootingMap α κ γ ω a₁ := fun a₁ ha₁ ↦ by
    have h1 := Real.rpow_pos_of_pos
      (hyperbolicProfile_pos_of_gt_threshold hγ hω ha₁ 1 ⟨zero_le_one, le_rfl⟩) (-(2 / α))
    rw [gaussianShootingMap_apply]
    exact mul_pos hγpow (by linarith [mul_nonneg hκ.le (hint_nn a₁ ha₁)])
  have hleft : Tendsto (gaussianShootingMap α κ γ ω) (𝓝[>] thr) atTop := by
    have hg1_lim : Tendsto (fun a₁ : ℝ ↦ hyperbolicProfile γ ω a₁ 1) (𝓝[>] thr) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hzero : hyperbolicProfile γ ω thr 1 = 0 := by
            simp only [hyperbolicProfile_apply, hthr_def, hyperbolicThreshold_apply, mul_one]
            field_simp [hshω.ne']; ring
          rw [← hzero]
          exact (hgp.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with a₁ ha₁
            exact hyperbolicProfile_pos_of_gt_threshold hγ hω ha₁ 1 ⟨zero_le_one, le_rfl⟩)
    refine tendsto_atTop_mono' _ ?_
      (((tendsto_rpow_neg_atTop_nhdsGT_zero (div_pos two_pos hα)).comp hg1_lim).const_mul_atTop
        hγpow)
    filter_upwards [self_mem_nhdsWithin] with a₁ ha₁
    rw [gaussianShootingMap_apply]; dsimp only [Function.comp_apply]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hκ.le (hint_nn a₁ ha₁)]) hγpow.le
  have hright : Tendsto (gaussianShootingMap α κ γ ω) atTop (𝓝 0) := by
    have hup : Tendsto (fun a₁ : ℝ ↦ γ ^ (2 / α) *
        ((γ + a₁ * ω) ^ (-(2 / α)) + κ * γ ^ (-(2 / α)) * pmShootingMap α (a₁ * ω / γ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun a₁ : ℝ ↦ (γ + a₁ * ω) ^ (-(2 / α))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (div_pos two_pos hα)).comp
          (tendsto_atTop_add_const_left atTop γ (tendsto_id.atTop_mul_const hω))
      have h2 : Tendsto (fun a₁ : ℝ ↦ κ * γ ^ (-(2 / α)) * pmShootingMap α (a₁ * ω / γ))
          atTop (𝓝 0) := by
        simpa [mul_div_assoc] using ((tendsto_pmShootingMap_zero_atTop hα hα2).comp
          (tendsto_id.atTop_mul_const (div_pos hω hγ))).const_mul (κ * γ ^ (-(2 / α)))
      simpa using (h1.add h2).const_mul (γ ^ (2 / α))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (by filter_upwards [eventually_gt_atTop thr] with a₁ ha₁; exact (hpos a₁ ha₁).le) ?_
    filter_upwards [eventually_gt_atTop (max thr 0)] with a₁ ha₁
    have ha₁_thr : thr < a₁ := (le_max_left thr 0).trans_lt ha₁
    have ha₁_pos : 0 < a₁ := (le_max_right thr 0).trans_lt ha₁
    have ha₁ω : 0 < a₁ * ω / γ := by positivity
    have hg_ge : ∀ τ ∈ Icc (0 : ℝ) 1, γ + a₁ * ω * τ ≤ hyperbolicProfile γ ω a₁ τ := fun τ hτ ↦ by
      rw [hyperbolicProfile_apply]
      nlinarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh (ω * τ)) hγ.le,
        mul_le_mul_of_nonneg_left (self_le_sinh_of_nonneg (mul_nonneg hω.le hτ.1)) ha₁_pos.le]
    have h1_le : (hyperbolicProfile γ ω a₁ 1) ^ (-(2 / α)) ≤ (γ + a₁ * ω) ^ (-(2 / α)) :=
      Real.rpow_le_rpow_of_nonpos (by nlinarith) (by simpa using hg_ge 1 ⟨zero_le_one, le_rfl⟩)
        hneg.le
    have hint_le : (∫ τ in (0 : ℝ)..1, (hyperbolicProfile γ ω a₁ τ) ^ (-(2 / α))) ≤
        γ ^ (-(2 / α)) * pmShootingMap α (a₁ * ω / γ) := by
      rw [pmShootingMap_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (((hgp.comp (continuous_const.prodMk continuous_id)).continuousOn.rpow_const fun τ hτ ↦
          Or.inl (hyperbolicProfile_pos_of_gt_threshold hγ hω ha₁_thr τ hτ).ne')
          |>.intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_const.mul ((continuous_const.add (continuous_const.mul continuous_id))
          |>.continuousOn.rpow_const fun τ hτ ↦ Or.inl (one_add_mul_pos_Ioi (by linarith) hτ).ne'))
          |>.intervalIntegrable_of_Icc zero_le_one) fun τ hτ ↦ ?_
      have hlin_pos : 0 < 1 + a₁ * ω / γ * τ := one_add_mul_pos_Ioi (by linarith) hτ
      have hfac : γ * (1 + a₁ * ω / γ * τ) = γ + a₁ * ω * τ := by field_simp [hγ.ne']
      rw [← Real.mul_rpow hγ.le hlin_pos.le, hfac]
      exact Real.rpow_le_rpow_of_nonpos (by nlinarith [hτ.1]) (hg_ge τ hτ) hneg.le
    rw [gaussianShootingMap_apply]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hint_le hκ.le])
      hγpow.le
  exact bijOn_Ioi_Ioi_of_strictAntiOn hcont hanti hpos hleft hright

/-! ### Section 4: Factor-language second derivative at $a_1 = 0$ -/

private lemma hasDerivAt_integral_pow_mul_one_add_mul_rpow (k : ℕ) (p : ℝ) {a₀ : ℝ}
    (ha₀ : -1 < a₀) :
    HasDerivAt (fun a : ℝ ↦ ∫ τ in (0 : ℝ)..1, τ ^ k * (1 + a * τ) ^ p)
      (p * ∫ τ in (0 : ℝ)..1, τ ^ (k + 1) * (1 + a₀ * τ) ^ (p - 1)) a₀ := by
  set r : ℝ := (a₀ + 1) / 2 with hr_def
  have hr : 0 < r := half_pos (by linarith)
  set s : Set ℝ := Ioo (a₀ - r) (a₀ + r)
  have hs : s ∈ 𝓝 a₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hs_gt : ∀ a ∈ s, -1 < a := fun a ha ↦ by linarith [ha.1, hr_def]
  set m : ℝ := min 1 (1 + (a₀ - r)); set M : ℝ := max 1 (1 + (a₀ + r))
  have hm : 0 < m := lt_min zero_lt_one (by linarith [hr_def])
  have hcont_F : ∀ a ∈ Ioi (-1 : ℝ),
      ContinuousOn (fun τ : ℝ ↦ τ ^ k * (1 + a * τ) ^ p) (Icc (0 : ℝ) 1) := fun a ha ↦
    (continuous_pow k).continuousOn.mul
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.rpow_const
        fun _ hτ ↦ Or.inl (one_add_mul_pos_Ioi ha hτ).ne')
  have hcont_F' : ContinuousOn
      (fun τ : ℝ ↦ p * (τ ^ (k + 1) * (1 + a₀ * τ) ^ (p - 1))) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((continuous_pow (k + 1)).continuousOn.mul
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.rpow_const
        fun _ hτ ↦ Or.inl (one_add_mul_pos_Ioi ha₀ hτ).ne'))
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun a τ ↦ τ ^ k * (1 + a * τ) ^ p)
    (F' := fun a τ ↦ p * (τ ^ (k + 1) * (1 + a * τ) ^ (p - 1)))
    (bound := fun _ ↦ |p| * max (m ^ (p - 1)) (M ^ (p - 1))) hs
    (by filter_upwards [hs] with a ha
        exact (hcont_F a (hs_gt a ha)).aestronglyMeasurable measurableSet_Icc |>.mono_measure
          (Measure.restrict_mono
            (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl))
    ((hcont_F a₀ ha₀).intervalIntegrable_of_Icc zero_le_one)
    (hcont_F'.aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl))
    ?_ intervalIntegrable_const ?_
  · rw [intervalIntegral.integral_const_mul] at hres; exact hres.2
  · refine Filter.Eventually.of_forall fun τ hτ a ha ↦ ?_
    rw [uIoc_of_le zero_le_one] at hτ; have hτ' := Ioc_subset_Icc_self hτ
    have h1_lo : m ≤ 1 + a * τ := by
      rcases le_or_gt 0 a with ha0 | ha0
      · exact (min_le_left _ _).trans (by nlinarith [hτ'.1])
      · exact (min_le_right _ _).trans (by nlinarith [ha.1, hτ'.2])
    have h1_hi : 1 + a * τ ≤ M := by
      rcases le_or_gt 0 a with ha0 | ha0
      · exact (by nlinarith [ha.2, hτ'.2] : 1 + a * τ ≤ 1 + (a₀ + r)).trans (le_max_right _ _)
      · exact (by nlinarith [hτ'.1] : 1 + a * τ ≤ 1).trans (le_max_left _ _)
    have hrpow_le : (1 + a * τ) ^ (p - 1) ≤ max (m ^ (p - 1)) (M ^ (p - 1)) := by
      rcases le_or_gt (p - 1) 0 with hp | hp
      · exact (Real.rpow_le_rpow_of_nonpos hm h1_lo hp).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (hm.le.trans h1_lo) h1_hi hp.le).trans (le_max_right _ _)
    have hτ_pow : τ ^ (k + 1) ≤ 1 := pow_le_one₀ hτ'.1 hτ'.2
    have hpow_nn : 0 ≤ (1 + a * τ) ^ (p - 1) := Real.rpow_nonneg (hm.le.trans h1_lo) _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hτ'.1 _),
      abs_of_nonneg hpow_nn]
    calc |p| * (τ ^ (k + 1) * (1 + a * τ) ^ (p - 1))
        ≤ |p| * (1 * (1 + a * τ) ^ (p - 1)) := by gcongr
      _ = |p| * (1 + a * τ) ^ (p - 1) := by rw [one_mul]
      _ ≤ |p| * max (m ^ (p - 1)) (M ^ (p - 1)) := by gcongr
  · refine Filter.Eventually.of_forall fun τ hτ a ha ↦ ?_
    rw [uIoc_of_le zero_le_one] at hτ
    have hpos := one_add_mul_pos_Ioi (hs_gt a ha) (Ioc_subset_Icc_self hτ)
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x * τ) τ a := by
      simpa using ((hasDerivAt_id a).mul_const τ).const_add 1
    refine ((hlin.rpow_const (p := p) (Or.inl hpos.ne')).const_mul (τ ^ k)).congr_deriv ?_; ring

/-- **Factor-language second derivative at $a_1 = 0$**: for $\theta \neq 1$, the first derivative
of `terminalForwardPrecision θ` has derivative $\frac{2\theta}{3(1-\theta)^2}$ at $a_1 = 0$,
matching $D(1) = 1 + \frac{\theta}{3(1-\theta)^2} a_1^2 + O(a_1^3)$. -/
theorem hasDerivAt_terminalForwardPrecision_second_zero {θ : ℝ} (hθ : θ ≠ 1) :
    HasDerivAt (deriv (terminalForwardPrecision θ)) (2 * θ / (3 * (1 - θ) ^ 2)) 0 := by
  set α : ℝ := 1 - θ with hα_def
  have hα : α ≠ 0 := sub_ne_zero.mpr hθ.symm
  set p : ℝ := -(2 / α) with hp_def
  let J : ℝ → ℝ := fun a ↦ ∫ τ in (0 : ℝ)..1, τ * (1 + a * τ) ^ (p - 1)
  have hshoot_eq : pmShootingMap α = fun a ↦ ∫ τ in (0 : ℝ)..1, (1 + a * τ) ^ p := by
    ext a; exact pmShootingMap_apply α a
  have hD_eq : terminalForwardPrecision θ = fun x ↦ (pmShootingMap α x)⁻¹ - x / α := by
    ext x; exact terminalForwardPrecision_apply θ x
  have hD_deriv : ∀ a ∈ Ioi (-1 : ℝ),
      deriv (terminalForwardPrecision θ) a = -(p * J a) / (pmShootingMap α a) ^ 2 - α⁻¹ := by
    intro a ha
    have hsd : HasDerivAt (pmShootingMap α) (p * J a) a := by
      rw [hshoot_eq]
      simpa only [pow_zero, one_mul, zero_add, pow_one, J] using
        hasDerivAt_integral_pow_mul_one_add_mul_rpow 0 p ha
    have hlin : HasDerivAt (fun x : ℝ ↦ x / α) α⁻¹ a := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id a).mul_const α⁻¹
    have hd : HasDerivAt (terminalForwardPrecision θ)
        (-(p * J a) / (pmShootingMap α a) ^ 2 - α⁻¹) a := by
      rw [hD_eq]; exact (hsd.inv (pmShootingMap_pos α ha).ne').sub hlin
    exact hd.deriv
  have hJ0 : J 0 = 1 / 2 := by
    simp only [J, zero_mul, add_zero, Real.one_rpow, mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ : ℝ ↦ τ ^ 2 / 2)
      (f' := fun τ : ℝ ↦ τ)
      (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).div_const 2)
      (continuous_id.intervalIntegrable 0 1)]
    norm_num
  have hsq : (∫ τ in (0 : ℝ)..1, τ ^ 2) = 1 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ : ℝ ↦ τ ^ 3 / 3)
      (fun x _ ↦ ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring))
      ((continuous_pow 2).intervalIntegrable 0 1)]
    norm_num
  have hJ_deriv : HasDerivAt J ((p - 1) / 3) 0 := by
    have h := hasDerivAt_integral_pow_mul_one_add_mul_rpow 1 (p - 1) (by norm_num : (-1 : ℝ) < 0)
    have hval : (p - 1) * (∫ τ in (0 : ℝ)..1, τ ^ (1 + 1) * (1 + (0 : ℝ) * τ) ^ (p - 1 - 1)) =
        (p - 1) / 3 := by
      simp only [zero_mul, add_zero, Real.one_rpow, mul_one]; rw [hsq]; ring
    rw [hval] at h; simpa only [pow_one, J] using h
  have hquot : HasDerivAt (fun a : ℝ ↦ -(p * J a) / (pmShootingMap α a) ^ 2 - α⁻¹)
      ((-(p * ((p - 1) / 3)) * (pmShootingMap α 0) ^ 2 -
          (-(p * J 0)) * (2 * (pmShootingMap α 0) ^ (2 - 1) * (-α⁻¹))) /
        ((pmShootingMap α 0) ^ 2) ^ 2) 0 := by
    have hnum : HasDerivAt (fun a : ℝ ↦ -(p * J a)) (-(p * ((p - 1) / 3))) 0 :=
      (hJ_deriv.const_mul p).neg
    have hden : HasDerivAt (fun a : ℝ ↦ (pmShootingMap α a) ^ 2)
        (2 * (pmShootingMap α 0) ^ (2 - 1) * (-α⁻¹)) 0 := by
      simpa only [Nat.cast_ofNat] using
        (hasDerivAt_pmShootingMap_zero α).fun_pow 2
    exact (hnum.div hden (by rw [pmShootingMap_zero_right]; norm_num)).sub_const α⁻¹
  have hev : deriv (terminalForwardPrecision θ) =ᶠ[𝓝 (0 : ℝ)]
      fun a ↦ -(p * J a) / (pmShootingMap α a) ^ 2 - α⁻¹ := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with a ha; exact hD_deriv a ha
  refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [pmShootingMap_zero_right, hJ0, hp_def, hα_def]; field_simp [hα]; ring

/-- Second iterated derivative of `terminalForwardPrecision θ` at $a_1 = 0$. -/
theorem iteratedDeriv_two_terminalForwardPrecision_zero {θ : ℝ} (hθ : θ ≠ 1) :
    iteratedDeriv 2 (terminalForwardPrecision θ) 0 = 2 * θ / (3 * (1 - θ) ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_terminalForwardPrecision_second_zero hθ).deriv

end Papers.arxiv_2609_27250
