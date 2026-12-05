module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Dell'Oro, Alberto Farina, Vittorino
   Pata, "Unified growth rates for operator semigroups under generalized Kreiss conditions",
   arXiv:2608.16217, https://arxiv.org/abs/2608.16217. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2608_16217.KreissGrowth
public import Papers.arxiv_2608_16217.RateAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.Analysis.Semigroups.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift

/-!
# Concrete Semigroup Growth Regimes and Infinite-Dimensional Hilbert-Space Witnesses

This module formalizes under standard Lean axioms the operator-norm growth rates and
`kreissLambda` asymptotics for $C_0$-semigroups on complex Hilbert spaces across all four concrete
generalized Kreiss rate families of Dell'Oro, Farina, and Pata (`arXiv:2608.16217`), together with
finite- and infinite-dimensional non-contractive and unbounded growing Hilbert-space semigroup
witnesses on $\mathbb{C} \oplus_2 \mathbb{C}$ and
$\ell^2(\mathbb{N}, \mathbb{C}) \oplus_2 \ell^2(\mathbb{N}, \mathbb{C})$.

For super-linear rate models ($t^\alpha$ with $\alpha > 1$, $t (\log(t + 1))^\beta$ with
$\beta > 0$, and $t \sqrt{\log(t + 1)} (\log \log(t + e))^\gamma$ with $\gamma > 0$), any global
Kreiss profile $g$ on a nontrivial space must satisfy $\liminf_{s \to 0^+} g(s) / s \ge 1$, so the
model rate prescribes the large-time / near-imaginary-axis behavior ($0 < \mathrm{Re}\,\lambda <
s_0$) and is extended away from the imaginary axis via Hille–Yosida. Each regime in Subsections 1–3
is therefore formalized in both global asymptotic-profile form (`g =O[atTop] ...`) and direct strip
resolvent form (`..._of_re_lt`).

## Main declarations

* Power super-linear growth ($t^\alpha$, $\alpha > 1$):
  `Papers.arxiv_2608_16217.tendsto_kreissLambda_powerRate_nhds`,
  `Papers.arxiv_2608_16217.not_tendsto_kreissLambda_powerRate_atTop`,
  `Papers.arxiv_2608_16217.isTheta_div_sqrt_kreissLambda_powerRate`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_powerRate`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_rpow`,
  `Papers.arxiv_2608_16217.isLittleO_norm_realOperator_powerRate_miaBound`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_powerRate_of_re_lt`.
* Fine logarithmic super-linear growth ($t (\log(t + 1))^\beta$, $\beta > 0$):
  `Papers.arxiv_2608_16217.isEquivalent_kreissLambda_logRate_lt_half`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_logRate_lt_half`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_logRate_lt_half_of_re_lt`,
  `Papers.arxiv_2608_16217.isEquivalent_kreissLambda_logRate_half`,
  `Papers.arxiv_2608_16217.isEquivalent_kreissLambda_sqrt_log`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_logRate_half`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_sqrt_log`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_sqrt_log_of_re_lt`,
  `Papers.arxiv_2608_16217.not_tendsto_kreissLambda_logRate_gt_half_atTop`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_logRate_gt_half`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_logRate_gt_half_of_re_lt`.
* Finer double-logarithmic super-linear growth
  ($t \sqrt{\log(t + 1)} (\log \log(t + e))^\gamma$, $\gamma > 0$):
  `Papers.arxiv_2608_16217.isEquivalent_kreissLambda_doubleLogRate_lt_half`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_doubleLogRate_lt_half`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_doubleLogRate_lt_half_of_re_lt`,
  `Papers.arxiv_2608_16217.isEquivalent_kreissLambda_doubleLogRate_half`,
  `Papers.arxiv_2608_16217.isEquivalent_kreissLambda_sqrt_doubleLog`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_doubleLogRate_half`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_sqrt_doubleLog`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_sqrt_doubleLog_of_re_lt`,
  `Papers.arxiv_2608_16217.not_tendsto_kreissLambda_doubleLogRate_gt_half_atTop`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_doubleLogRate_gt_half`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_doubleLogRate_gt_half_of_re_lt`.
* Linear standard-Kreiss growth ($C t$, $C \ge 1$):
  `Papers.arxiv_2608_16217.isEquivalent_kreissLambda_linearRate`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_linearRate`,
  `Papers.arxiv_2608_16217.isLittleO_norm_realOperator_linearRate_id`.
* Concrete finite- and infinite-dimensional Hilbert-space semigroup witnesses:
  `Papers.arxiv_2608_16217.Ell2BlockHilbert`,
  `Papers.arxiv_2608_16217.not_finiteDimensional_ell2BlockHilbert`,
  `Papers.arxiv_2608_16217.dampedJordanWithLp_standardKreiss_witness`,
  `Papers.arxiv_2608_16217.infiniteDim_unbounded_generalizedKreiss_witness`,
  `Papers.arxiv_2608_16217.infiniteDim_unbounded_powerRate_witness`,
  `Papers.arxiv_2608_16217.infiniteDim_nonContractive_standardKreiss_witness`,
  `Papers.arxiv_2608_16217.infiniteDim_nonContractive_powerRate_witness`,
  `Papers.arxiv_2608_16217.infiniteDim_nonContractive_logRate_witness`,
  `Papers.arxiv_2608_16217.infiniteDim_nonContractive_doubleLogRate_witness`.

## Source correspondence

* `Amarena.tex`:
  - Remark 1.2 and Section 3.1 / Table 1 (`Amarena.tex`, lines 110–116, 245–263): asymptotic and
    strip-resolvent power super-linear semigroup bounds and integrable `kreissLambda` regime for
    $\alpha > 1$.
  - Remark 1.2 and Section 3.2 / Table 2 (`Amarena.tex`, lines 110–116, 265–318): asymptotic and
    strip-resolvent logarithmic super-linear semigroup bounds and `kreissLambda` asymptotics across
    $\beta \in (0, 1/2)$, $\beta = 1/2$, and $\beta > 1/2$.
  - Remark 1.2 and Section 3.3 / Table 3 (`Amarena.tex`, lines 110–116, 320–383): asymptotic and
    strip-resolvent double-logarithmic super-linear semigroup bounds and `kreissLambda` asymptotics
    across $\gamma \in (0, 1/2)$, $\gamma = 1/2$, and $\gamma > 1/2$.
  - Section 3.4 and Table 4 (`Amarena.tex`, lines 385–410): standard Kreiss linear profile
    $g(t) = C t$ ($C \ge 1$), $\Lambda(t) \sim (\log t) / C^2$, and
    $\|T(t)\| = O(t / \sqrt{\log t})$.
  - Finite- and infinite-dimensional Hilbert-space witnesses across all four rate families:
    `dampedJordanWithLp_standardKreiss_witness`, `Ell2BlockHilbert`,
    `infiniteDim_unbounded_generalizedKreiss_witness`,
    `infiniteDim_unbounded_powerRate_witness`,
    `infiniteDim_nonContractive_standardKreiss_witness`,
    `infiniteDim_nonContractive_powerRate_witness`,
    `infiniteDim_nonContractive_logRate_witness`, and
    `infiniteDim_nonContractive_doubleLogRate_witness`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Asymptotics Complex Filter MeasureTheory Set TauCeti.Semigroups
open scoped Asymptotics ComplexConjugate ENNReal InnerProductSpace Interval NNReal Topology lp

namespace Papers.arxiv_2608_16217

/-! ### 0. Private Asymptotic and Tail-Integrability Bridges for `kreissLambda` -/

section PrivateBridges

private lemma tendsto_atTop_of_isEquivalent {u v : ℝ → ℝ} (huv : u ~[atTop] v)
    (hv : Tendsto v atTop atTop) : Tendsto u atTop atTop := by
  have hv_pos : ∀ᶠ t in atTop, 0 < v t := hv.eventually_gt_atTop 0
  have h_ratio : Tendsto (u / v) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hv_pos.mono fun _ h ↦ h.ne')).mp huv
  have h_half : ∀ᶠ t in atTop, (1 / 2 : ℝ) * v t ≤ u t := by
    filter_upwards [hv_pos, (tendsto_order.mp h_ratio).1 (1 / 2) (by norm_num)] with t hvt hgt
    exact ((lt_div_iff₀ hvt).mp hgt).le
  exact tendsto_atTop_mono' atTop h_half (hv.const_mul_atTop (by norm_num))

private lemma kreissLambda_eq_fun (g : ℝ → ℝ) :
    kreissLambda g = fun t : ℝ ↦ ∫ s in (2 : ℝ)..t, s / (g s) ^ 2 :=
  funext (kreissLambda_apply g)

private lemma tendsto_kreissLambda_nhds_of_integrableOn {g : ℝ → ℝ}
    (hint : IntegrableOn (fun s : ℝ ↦ s / (g s) ^ 2) (Set.Ioi 2)) :
    Tendsto (kreissLambda g) atTop (𝓝 (∫ s in Set.Ioi (2 : ℝ), s / (g s) ^ 2)) := by
  rw [kreissLambda_eq_fun]
  exact intervalIntegral_tendsto_integral_Ioi (2 : ℝ) hint tendsto_id

private lemma integral_Ioi_kreissIntegrand_pos {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0))
    (hint : IntegrableOn (fun s : ℝ ↦ s / (g s) ^ 2) (Set.Ioi 2)) :
    0 < ∫ s in Set.Ioi (2 : ℝ), s / (g s) ^ 2 := by
  have h3_pos : 0 < kreissLambda g 3 := kreissLambda_pos hg_pos hg_mono (by norm_num)
  have h3_le : kreissLambda g 3 ≤ ∫ s in Set.Ioi (2 : ℝ), s / (g s) ^ 2 :=
    ge_of_tendsto (tendsto_kreissLambda_nhds_of_integrableOn hint)
      ((eventually_ge_atTop (3 : ℝ)).mono fun _ ht ↦
        kreissLambda_monotoneOn hg_pos hg_mono (Set.mem_Ici.mpr (by norm_num))
          (Set.mem_Ici.mpr (by linarith)) ht)
  exact h3_pos.trans_le h3_le

private lemma isTheta_div_sqrt_kreissLambda_of_integrableOn {g G : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0))
    (hint : IntegrableOn (fun s : ℝ ↦ s / (g s) ^ 2) (Set.Ioi 2))
    (hgG : g =Θ[atTop] G) :
    (fun t : ℝ ↦ g t / Real.sqrt (kreissLambda g t)) =Θ[atTop] G := by
  set L : ℝ := ∫ s in Set.Ioi (2 : ℝ), s / (g s) ^ 2
  have hL_pos : 0 < L := integral_Ioi_kreissIntegrand_pos hg_pos hg_mono hint
  have h_tend : Tendsto (kreissLambda g) atTop (𝓝 L) :=
    tendsto_kreissLambda_nhds_of_integrableOn hint
  have h_upper : ∀ᶠ t : ℝ in atTop, kreissLambda g t < 2 * L :=
    (tendsto_order.mp h_tend).2 (2 * L) (by linarith)
  have h_rev : g =O[atTop] (fun t : ℝ ↦ g t / Real.sqrt (kreissLambda g t)) := by
    refine IsBigO.of_bound (Real.sqrt (2 * L)) ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ), h_upper] with t ht hlt
    have hgt_pos : 0 < g t := hg_pos t (by linarith)
    have hΛ_pos : 0 < kreissLambda g t := kreissLambda_pos hg_pos hg_mono ht
    have hsqrt_pos : 0 < Real.sqrt (kreissLambda g t) := Real.sqrt_pos.mpr hΛ_pos
    rw [Real.norm_of_nonneg hgt_pos.le, Real.norm_of_nonneg (by positivity)]
    calc g t = Real.sqrt (kreissLambda g t) * (g t / Real.sqrt (kreissLambda g t)) :=
          (mul_div_cancel₀ _ hsqrt_pos.ne').symm
      _ ≤ Real.sqrt (2 * L) * (g t / Real.sqrt (kreissLambda g t)) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlt.le) (by positivity)
  exact IsTheta.trans ⟨isBigO_div_sqrt_kreissLambda_self hg_pos hg_mono, h_rev⟩ hgG

end PrivateBridges

/-! ### 1. Power Super-Linear Growth (`1 < α`) -/

section PowerSuperLinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For $\alpha > 1$, `kreissLambda (powerRate α)` converges as $t \to \infty$ to the finite
positive improper integral $\int_2^\infty s / (s^\alpha)^2 \, \mathrm{d}s$. -/
theorem tendsto_kreissLambda_powerRate_nhds {α : ℝ} (hα : 1 < α) :
    Tendsto (kreissLambda (powerRate α)) atTop
      (𝓝 (∫ s in Set.Ioi (2 : ℝ), s / (powerRate α s) ^ 2)) :=
  tendsto_kreissLambda_nhds_of_integrableOn (integrableOn_powerRate_kreissIntegrand hα)

/-- For $\alpha > 1$, `kreissLambda (powerRate α)` does not diverge to $+\infty$ as $t \to \infty$
because $s \mapsto s / (s^\alpha)^2$ is integrable on $(2, \infty)$. -/
theorem not_tendsto_kreissLambda_powerRate_atTop {α : ℝ} (hα : 1 < α) :
    ¬ Tendsto (kreissLambda (powerRate α)) atTop atTop := by
  rw [tendsto_kreissLambda_atTop_iff_not_integrableOn (fun _ hs ↦ powerRate_pos hs)
    (powerRate_monotoneOn (by linarith)), not_not]
  exact integrableOn_powerRate_kreissIntegrand hα

/-- Explicit-power form: for $\alpha > 1$, `kreissLambda (fun t ↦ t ^ α)` does not tend to
$+\infty$ as $t \to \infty$. -/
theorem not_tendsto_kreissLambda_rpow_atTop {α : ℝ} (hα : 1 < α) :
    ¬ Tendsto (kreissLambda (fun t : ℝ ↦ t ^ α)) atTop atTop :=
  powerRate_def α ▸ not_tendsto_kreissLambda_powerRate_atTop hα

/-- For $\alpha > 1$, the unified Kreiss ratio `t ↦ powerRate α t / √(kreissLambda (powerRate α) t)`
has exact asymptotic order $\Theta(t^\alpha)$ as $t \to \infty$. -/
theorem isTheta_div_sqrt_kreissLambda_powerRate {α : ℝ} (hα : 1 < α) :
    (fun t : ℝ ↦ powerRate α t / Real.sqrt (kreissLambda (powerRate α) t)) =Θ[atTop]
      (fun t : ℝ ↦ t ^ α) :=
  isTheta_div_sqrt_kreissLambda_of_integrableOn (fun _ hs ↦ powerRate_pos hs)
    (powerRate_monotoneOn (by linarith)) (integrableOn_powerRate_kreissIntegrand hα)
    (powerRate_def α ▸ isTheta_rfl)

/-- **Power super-linear semigroup growth bound**: if `S` is a complex-linear $C_0$-semigroup on a
complex Hilbert space `H` whose generator satisfies `HasGeneralizedKreissBound` with a profile `g`
satisfying `g =O[atTop] powerRate α` for $\alpha > 1$, then `‖S.realOperator t‖ = O(t ^ α)` as
$t \to \infty$. -/
theorem isBigO_norm_realOperator_powerRate (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {α : ℝ} (hα : 1 < α) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] powerRate α) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ α) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_isBigO S hS hK
    (fun _ hs ↦ powerRate_pos hs) (powerRate_monotoneOn (zero_le_one.trans hα.le)) hg).trans
    (by simpa only [kreissLambda_apply, ← powerRate_def] using isBigO_kreissRatio_powerRate α)

/-- Convenience specialization of `isBigO_norm_realOperator_powerRate` written directly with the
asymptotic bound `g =O[atTop] fun t : ℝ ↦ t ^ α` for $\alpha > 1$. -/
theorem isBigO_norm_realOperator_rpow (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {α : ℝ} (hα : 1 < α) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] fun t : ℝ ↦ t ^ α) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ α) :=
  isBigO_norm_realOperator_powerRate S hS hα hK (powerRate_def α ▸ hg)

/-- Strict asymptotic improvement in the power super-linear regime ($\alpha > 1$): under
`HasGeneralizedKreissBound (S.complexGenerator hS) g` with `g =O[atTop] powerRate α`, the semigroup
norm satisfies `‖S.realOperator t‖ = o(t ^ (2 * α - 1) / √(log t))` as $t \to \infty$. -/
theorem isLittleO_norm_realOperator_powerRate_miaBound (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {α : ℝ} (hα : 1 < α) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] powerRate α) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop]
      (fun t : ℝ ↦ t ^ (2 * α - 1) / Real.sqrt (Real.log t)) :=
  (isBigO_norm_realOperator_powerRate S hS hα hK hg).trans_isLittleO
    (by simpa only [powerRate_def] using isLittleO_powerRate_miaBound hα)

/-- Strip-resolvent power super-linear semigroup growth bound: if `0 < s₀`,
`S.growthBound < (s₀ : EReal)`, $\alpha > 1$, and `S.complexGenerator hS` satisfies the resolvent
estimate `‖(S.complexGenerator hS).resolvent z‖ ≤ powerRate α (1 / z.re)` on the strip
`{z : ℂ | 0 < z.re ∧ z.re < s₀}`, then `‖S.realOperator t‖ = O(t ^ α)` as $t \to \infty$. -/
theorem isBigO_norm_realOperator_powerRate_of_re_lt (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {s₀ α : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_gt : S.growthBound < (s₀ : EReal)) (hα : 1 < α)
    (hmem : {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet)
    (hbound : ∀ z : ℂ, 0 < z.re → z.re < s₀ →
      ‖(S.complexGenerator hS).resolvent z‖ ≤ powerRate α (1 / z.re)) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ α) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_re_lt S hS hs₀_pos hs₀_gt
    (fun _ hs ↦ powerRate_pos hs) (powerRate_monotoneOn (zero_le_one.trans hα.le))
    hmem hbound).trans
    (by simpa only [kreissLambda_apply, ← powerRate_def] using isBigO_kreissRatio_powerRate α)

end PowerSuperLinear

/-! ### 2. Fine Logarithmic Super-Linear Growth (`0 < β`) -/

section FineLogSuperLinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For $\beta < 1 / 2$, `kreissLambda (logRate β)` is asymptotically equivalent to
$(\log t)^{1 - 2\beta} / (1 - 2\beta)$ as $t \to \infty$. -/
theorem isEquivalent_kreissLambda_logRate_lt_half {β : ℝ} (hβ : β < 1 / 2) :
    kreissLambda (logRate β) ~[atTop]
      (fun t : ℝ ↦ (Real.log t) ^ (1 - 2 * β) / (1 - 2 * β)) := by
  rw [kreissLambda_eq_fun]; exact isEquivalent_integral_logRate_lt_half hβ

/-- **Fine super-linear semigroup growth bound ($0 < \beta < 1 / 2$)**: if `S` is a complex-linear
$C_0$-semigroup on a complex Hilbert space `H` whose generator satisfies
`HasGeneralizedKreissBound (S.complexGenerator hS) g` with `g =O[atTop] logRate β` for
$0 < \beta < 1 / 2$, then
`‖S.realOperator t‖ = O(t * (log t)^β / √((log t)^(1 - 2 * β)))` as $t \to \infty$. -/
theorem isBigO_norm_realOperator_logRate_lt_half (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {β : ℝ} (hβ₀ : 0 < β) (hβ : β < 1 / 2) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] logRate β) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t * (Real.log t) ^ β / Real.sqrt ((Real.log t) ^ (1 - 2 * β))) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_isBigO S hS hK
    (fun _ hs ↦ logRate_pos hs) (logRate_monotoneOn hβ₀.le) hg).trans
    (by simpa only [kreissLambda_apply] using isBigO_kreissRatio_logRate_lt_half hβ)

/-- Strict improvement over `O(t * (log t)^β)` for $0 < \beta < 1 / 2$: under
`HasGeneralizedKreissBound (S.complexGenerator hS) g` with `g =O[atTop] logRate β`,
`‖S.realOperator t‖ = o(t * (log t)^β)` as $t \to \infty$. -/
theorem isLittleO_norm_realOperator_logRate_lt_half_genKreiss
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {β : ℝ} (hβ₀ : 0 < β)
    (hβ : β < 1 / 2) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] logRate β) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop] (fun t : ℝ ↦ t * (Real.log t) ^ β) :=
  (isBigO_norm_realOperator_logRate_lt_half S hS hβ₀ hβ hK hg).trans_isLittleO
    (isLittleO_logRate_lt_half_genKreiss hβ)

/-- Strip-resolvent fine super-linear semigroup growth bound ($0 < \beta < 1 / 2$): if `0 < s₀`,
`S.growthBound < (s₀ : EReal)`, and `‖(S.complexGenerator hS).resolvent z‖ ≤ logRate β (1 / z.re)`
on `{z : ℂ | 0 < z.re ∧ z.re < s₀}`, then
`‖S.realOperator t‖ = O(t * (log t)^β / √((log t)^(1 - 2 * β)))` as $t \to \infty$. -/
theorem isBigO_norm_realOperator_logRate_lt_half_of_re_lt (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {s₀ β : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_gt : S.growthBound < (s₀ : EReal)) (hβ₀ : 0 < β) (hβ : β < 1 / 2)
    (hmem : {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet)
    (hbound : ∀ z : ℂ, 0 < z.re → z.re < s₀ →
      ‖(S.complexGenerator hS).resolvent z‖ ≤ logRate β (1 / z.re)) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t * (Real.log t) ^ β / Real.sqrt ((Real.log t) ^ (1 - 2 * β))) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_re_lt S hS hs₀_pos hs₀_gt
    (fun _ hs ↦ logRate_pos hs) (logRate_monotoneOn hβ₀.le) hmem hbound).trans
    (by simpa only [kreissLambda_apply] using isBigO_kreissRatio_logRate_lt_half hβ)

/-- At the critical exponent $\beta = 1 / 2$, `kreissLambda (logRate (1 / 2))` satisfies
$\Lambda(t) \sim \log \log t$ as $t \to \infty$. -/
theorem isEquivalent_kreissLambda_logRate_half :
    kreissLambda (logRate (1 / 2)) ~[atTop] (fun t : ℝ ↦ Real.log (Real.log t)) := by
  rw [kreissLambda_eq_fun]; exact isEquivalent_integral_logRate_half

/-- Explicit square-root form at $\beta = 1 / 2$: for $g(t) = t \sqrt{\log(t + 1)}$,
`kreissLambda (fun t ↦ t * √(log(t + 1)))` is asymptotically equivalent to $\log \log t$ as
$t \to \infty$. -/
theorem isEquivalent_kreissLambda_sqrt_log :
    kreissLambda (fun t : ℝ ↦ t * Real.sqrt (Real.log (t + 1))) ~[atTop]
      (fun t : ℝ ↦ Real.log (Real.log t)) :=
  logRate_one_half_eq ▸ isEquivalent_kreissLambda_logRate_half

/-- **Critical logarithmic semigroup growth bound ($\beta = 1 / 2$, `logRate (1 / 2)`)**: if `S`
satisfies `HasGeneralizedKreissBound (S.complexGenerator hS) g` with
`g =O[atTop] logRate (1 / 2)`, then `‖S.realOperator t‖ = O(t * √(log t) / √(log (log t)))` as
$t \to \infty$. -/
theorem isBigO_norm_realOperator_logRate_half (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] logRate (1 / 2)) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t * Real.sqrt (Real.log t) / Real.sqrt (Real.log (Real.log t))) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_isBigO S hS hK
    (fun _ hs ↦ logRate_pos hs) (logRate_monotoneOn (by norm_num)) hg).trans
    (by simpa only [kreissLambda_apply] using isBigO_kreissRatio_logRate_half)

/-- **Critical logarithmic semigroup growth bound ($\beta = 1 / 2$, explicit square-root form)**:
if `S` satisfies `HasGeneralizedKreissBound (S.complexGenerator hS) g` with
`g =O[atTop] fun t ↦ t * Real.sqrt (Real.log (t + 1))`, then
`‖S.realOperator t‖ = O(t * √(log t) / √(log (log t)))` as $t \to \infty$. -/
theorem isBigO_norm_realOperator_sqrt_log (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] fun t : ℝ ↦ t * Real.sqrt (Real.log (t + 1))) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t * Real.sqrt (Real.log t) / Real.sqrt (Real.log (Real.log t))) :=
  isBigO_norm_realOperator_logRate_half S hS hK (logRate_one_half_eq.symm ▸ hg)

/-- At $\beta = 1 / 2$, `‖S.realOperator t‖ = o(t * √(log t))` under
`HasGeneralizedKreissBound (S.complexGenerator hS) g` with
`g =O[atTop] fun t ↦ t * √(log(t + 1))`. -/
theorem isLittleO_norm_realOperator_sqrt_log_classical (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] fun t : ℝ ↦ t * Real.sqrt (Real.log (t + 1))) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop] (fun t : ℝ ↦ t * Real.sqrt (Real.log t)) :=
  (isBigO_norm_realOperator_sqrt_log S hS hK hg).trans_isLittleO isLittleO_logRate_half_classical

/-- Strip-resolvent critical logarithmic semigroup growth bound ($\beta = 1 / 2$): if `0 < s₀`,
`S.growthBound < (s₀ : EReal)`, and
`‖(S.complexGenerator hS).resolvent z‖ ≤ (1 / z.re) * √(log (1 / z.re + 1))` on
`{z : ℂ | 0 < z.re ∧ z.re < s₀}`, then
`‖S.realOperator t‖ = O(t * √(log t) / √(log (log t)))` as $t \to \infty$. -/
theorem isBigO_norm_realOperator_sqrt_log_of_re_lt (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_gt : S.growthBound < (s₀ : EReal))
    (hmem : {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet)
    (hbound : ∀ z : ℂ, 0 < z.re → z.re < s₀ →
      ‖(S.complexGenerator hS).resolvent z‖ ≤
        (1 / z.re) * Real.sqrt (Real.log (1 / z.re + 1))) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t * Real.sqrt (Real.log t) / Real.sqrt (Real.log (Real.log t))) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_re_lt S hS hs₀_pos hs₀_gt
    (fun _ hs ↦ logRate_pos (β := 1 / 2) hs) (logRate_monotoneOn (by norm_num)) hmem
    (fun z hz hlt ↦ (hbound z hz hlt).trans_eq (logRate_one_half _).symm)).trans
    (by simpa only [kreissLambda_apply] using isBigO_kreissRatio_logRate_half)

/-- For $\beta > 1 / 2$, `kreissLambda (logRate β)` does not diverge to $+\infty$ as $t \to \infty$
because $s \mapsto s / (\mathrm{logRate}\,\beta\,s)^2$ is integrable on $(2, \infty)$. -/
theorem not_tendsto_kreissLambda_logRate_gt_half_atTop {β : ℝ} (hβ : 1 / 2 < β) :
    ¬ Tendsto (kreissLambda (logRate β)) atTop atTop := by
  rw [tendsto_kreissLambda_atTop_iff_not_integrableOn (fun _ hs ↦ logRate_pos hs)
    (logRate_monotoneOn (by linarith)), not_not]
  exact integrableOn_logRate_kreissIntegrand hβ

/-- For $\beta > 1 / 2$, the unified Kreiss ratio `logRate β t / √(kreissLambda (logRate β) t)` has
exact asymptotic order $\Theta(t (\log t)^\beta)$ as $t \to \infty$. -/
theorem isTheta_div_sqrt_kreissLambda_logRate_gt_half {β : ℝ} (hβ : 1 / 2 < β) :
    (fun t : ℝ ↦ logRate β t / Real.sqrt (kreissLambda (logRate β) t)) =Θ[atTop]
      (fun t : ℝ ↦ t * (Real.log t) ^ β) :=
  isTheta_div_sqrt_kreissLambda_of_integrableOn (fun _ hs ↦ logRate_pos hs)
    (logRate_monotoneOn (by linarith)) (integrableOn_logRate_kreissIntegrand hβ)
    (logRate_isEquivalent β).isTheta

/-- **Fine super-linear semigroup growth bound ($\beta > 1 / 2$ regime)**: if $\beta > 1 / 2$ and
`S` satisfies `HasGeneralizedKreissBound (S.complexGenerator hS) g` with `g =O[atTop] logRate β`,
then `‖S.realOperator t‖ = O(t * (log t)^β)` as $t \to \infty$. -/
theorem isBigO_norm_realOperator_logRate_gt_half (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {β : ℝ} (hβ : 1 / 2 < β) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] logRate β) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t * (Real.log t) ^ β) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_isBigO S hS hK
    (fun _ hs ↦ logRate_pos hs) (logRate_monotoneOn (by linarith)) hg).trans
    (by simpa only [kreissLambda_apply] using isBigO_kreissRatio_logRate_gt_half β)

/-- For $\beta > 1 / 2$, `‖S.realOperator t‖ = o(t * (log t)^(2 * β - 1 / 2))` under
`HasGeneralizedKreissBound (S.complexGenerator hS) g` with `g =O[atTop] logRate β`. -/
theorem isLittleO_norm_realOperator_logRate_gt_half_miaBound
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {β : ℝ} (hβ : 1 / 2 < β)
    {g : ℝ → ℝ} (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] logRate β) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop]
      (fun t : ℝ ↦ t * (Real.log t) ^ (2 * β - 1 / 2)) :=
  (isBigO_norm_realOperator_logRate_gt_half S hS hβ hK hg).trans_isLittleO
    (isLittleO_logRate_gt_half_miaBound hβ)

/-- Strip-resolvent fine super-linear semigroup growth bound ($\beta > 1 / 2$): if `0 < s₀`,
`S.growthBound < (s₀ : EReal)`, $\beta > 1 / 2$, and
`‖(S.complexGenerator hS).resolvent z‖ ≤ logRate β (1 / z.re)` on
`{z : ℂ | 0 < z.re ∧ z.re < s₀}`, then `‖S.realOperator t‖ = O(t * (log t)^β)` as
$t \to \infty$. -/
theorem isBigO_norm_realOperator_logRate_gt_half_of_re_lt
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {s₀ β : ℝ}
    (hs₀_pos : 0 < s₀) (hs₀_gt : S.growthBound < (s₀ : EReal)) (hβ : 1 / 2 < β)
    (hmem : {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet)
    (hbound : ∀ z : ℂ, 0 < z.re → z.re < s₀ →
      ‖(S.complexGenerator hS).resolvent z‖ ≤ logRate β (1 / z.re)) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t * (Real.log t) ^ β) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_re_lt S hS hs₀_pos hs₀_gt
    (fun _ hs ↦ logRate_pos hs) (logRate_monotoneOn (by linarith)) hmem hbound).trans
    (by simpa only [kreissLambda_apply] using isBigO_kreissRatio_logRate_gt_half β)

end FineLogSuperLinear

/-! ### 3. Finer Double-Logarithmic Super-Linear Growth (`0 < γ`) -/

section FinerDoubleLogSuperLinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For $\gamma < 1 / 2$, `kreissLambda (doubleLogRate γ)` is asymptotically equivalent to
$(\log \log t)^{1 - 2\gamma} / (1 - 2\gamma)$ as $t \to \infty$. -/
theorem isEquivalent_kreissLambda_doubleLogRate_lt_half {γ : ℝ} (hγ : γ < 1 / 2) :
    kreissLambda (doubleLogRate γ) ~[atTop]
      (fun t : ℝ ↦ (Real.log (Real.log t)) ^ (1 - 2 * γ) / (1 - 2 * γ)) := by
  rw [kreissLambda_eq_fun]; exact isEquivalent_integral_doubleLogRate_lt_half hγ

/-- **Finer double-logarithmic semigroup growth bound ($0 < \gamma < 1 / 2$)**: if `S` satisfies
`HasGeneralizedKreissBound (S.complexGenerator hS) g` with `g =O[atTop] doubleLogRate γ` for
$0 < \gamma < 1 / 2$, then
`‖S.realOperator t‖ = O(t * √(log t) * (log (log t))^γ / √((log (log t))^(1 - 2 * γ)))` as
$t \to \infty$. -/
theorem isBigO_norm_realOperator_doubleLogRate_lt_half (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {γ : ℝ} (hγ₀ : 0 < γ) (hγ : γ < 1 / 2) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] doubleLogRate γ) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ /
        Real.sqrt ((Real.log (Real.log t)) ^ (1 - 2 * γ))) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_isBigO S hS hK
    (fun _ hs ↦ doubleLogRate_pos hs) (doubleLogRate_monotoneOn hγ₀.le) hg).trans
    (by simpa only [kreissLambda_apply] using isBigO_kreissRatio_doubleLogRate_lt_half hγ)

/-- Strict improvement over both classical bounds for $0 < \gamma < 1 / 2$ under
`HasGeneralizedKreissBound (S.complexGenerator hS) g` with `g =O[atTop] doubleLogRate γ`. -/
theorem isLittleO_norm_realOperator_doubleLogRate_lt_half_classical
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ : γ < 1 / 2) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] doubleLogRate γ) :
    ((fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop]
        (fun t : ℝ ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ)) ∧
      ((fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop]
        (fun t : ℝ ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ (2 * γ))) :=
  ⟨(isBigO_norm_realOperator_doubleLogRate_lt_half S hS hγ₀ hγ hK hg).trans_isLittleO
      (isLittleO_doubleLogRate_lt_half_genKreiss hγ),
    (isBigO_norm_realOperator_doubleLogRate_lt_half S hS hγ₀ hγ hK hg).trans_isLittleO
      (isLittleO_doubleLogRate_lt_half_miaBound γ)⟩

/-- Strip-resolvent finer double-logarithmic semigroup growth bound ($0 < \gamma < 1 / 2$): if
`0 < s₀`, `S.growthBound < (s₀ : EReal)`, and
`‖(S.complexGenerator hS).resolvent z‖ ≤ doubleLogRate γ (1 / z.re)` on
`{z : ℂ | 0 < z.re ∧ z.re < s₀}`, then
`‖S.realOperator t‖ = O(t * √(log t) * (log (log t))^γ / √((log (log t))^(1 - 2 * γ)))` as
$t \to \infty$. -/
theorem isBigO_norm_realOperator_doubleLogRate_lt_half_of_re_lt
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {s₀ γ : ℝ}
    (hs₀_pos : 0 < s₀) (hs₀_gt : S.growthBound < (s₀ : EReal))
    (hγ₀ : 0 < γ) (hγ : γ < 1 / 2)
    (hmem : {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet)
    (hbound : ∀ z : ℂ, 0 < z.re → z.re < s₀ →
      ‖(S.complexGenerator hS).resolvent z‖ ≤ doubleLogRate γ (1 / z.re)) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ /
        Real.sqrt ((Real.log (Real.log t)) ^ (1 - 2 * γ))) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_re_lt S hS hs₀_pos hs₀_gt
    (fun _ hs ↦ doubleLogRate_pos hs) (doubleLogRate_monotoneOn hγ₀.le) hmem hbound).trans
    (by simpa only [kreissLambda_apply] using isBigO_kreissRatio_doubleLogRate_lt_half hγ)

/-- At the critical exponent $\gamma = 1 / 2$, `kreissLambda (doubleLogRate (1 / 2))` satisfies
$\Lambda(t) \sim \log \log \log t$ as $t \to \infty$. -/
theorem isEquivalent_kreissLambda_doubleLogRate_half :
    kreissLambda (doubleLogRate (1 / 2)) ~[atTop]
      (fun t : ℝ ↦ Real.log (Real.log (Real.log t))) := by
  rw [kreissLambda_eq_fun]; exact isEquivalent_integral_doubleLogRate_half

/-- Explicit square-root form at $\gamma = 1 / 2$: for
$g(t) = t \sqrt{\log(t + 1)} \sqrt{\log \log(t + e)}$, `kreissLambda g` is asymptotically
equivalent to $\log \log \log t$ as $t \to \infty$. -/
theorem isEquivalent_kreissLambda_sqrt_doubleLog :
    kreissLambda
      (fun t : ℝ ↦ t * Real.sqrt (Real.log (t + 1)) *
        Real.sqrt (Real.log (Real.log (t + Real.exp 1)))) ~[atTop]
      (fun t : ℝ ↦ Real.log (Real.log (Real.log t))) :=
  doubleLogRate_one_half_eq ▸ isEquivalent_kreissLambda_doubleLogRate_half

/-- **Critical double-logarithmic semigroup growth bound ($\gamma = 1 / 2$,
`doubleLogRate (1 / 2)`)**: if `S` satisfies
`HasGeneralizedKreissBound (S.complexGenerator hS) g` with
`g =O[atTop] doubleLogRate (1 / 2)`, then
`‖S.realOperator t‖ = O(t * √(log t) * √(log (log t)) / √(log (log (log t))))` as
$t \to \infty$. -/
theorem isBigO_norm_realOperator_doubleLogRate_half (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] doubleLogRate (1 / 2)) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t * Real.sqrt (Real.log t) * Real.sqrt (Real.log (Real.log t)) /
        Real.sqrt (Real.log (Real.log (Real.log t)))) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_isBigO S hS hK
    (fun _ hs ↦ doubleLogRate_pos hs) (doubleLogRate_monotoneOn (by norm_num)) hg).trans
    (by simpa only [kreissLambda_apply] using isBigO_kreissRatio_doubleLogRate_half)

/-- **Critical double-logarithmic semigroup growth bound ($\gamma = 1 / 2$, explicit square-root
form)**: if `S` satisfies `HasGeneralizedKreissBound (S.complexGenerator hS) g` with
`g =O[atTop] fun t ↦ t * √(log (t + 1)) * √(log (log (t + exp 1)))`, then
`‖S.realOperator t‖ = O(t * √(log t) * √(log (log t)) / √(log (log (log t))))` as
$t \to \infty$. -/
theorem isBigO_norm_realOperator_sqrt_doubleLog (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] fun t : ℝ ↦ t * Real.sqrt (Real.log (t + 1)) *
      Real.sqrt (Real.log (Real.log (t + Real.exp 1)))) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t * Real.sqrt (Real.log t) * Real.sqrt (Real.log (Real.log t)) /
        Real.sqrt (Real.log (Real.log (Real.log t)))) :=
  isBigO_norm_realOperator_doubleLogRate_half S hS hK (doubleLogRate_one_half_eq.symm ▸ hg)

/-- At $\gamma = 1 / 2$, strict improvement over both classical bounds under
`HasGeneralizedKreissBound (S.complexGenerator hS) g` with
`g =O[atTop] fun t ↦ t * √(log (t + 1)) * √(log (log (t + exp 1)))`. -/
theorem isLittleO_norm_realOperator_sqrt_doubleLog_classical (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] fun t : ℝ ↦ t * Real.sqrt (Real.log (t + 1)) *
      Real.sqrt (Real.log (Real.log (t + Real.exp 1)))) :
    ((fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop]
        (fun t : ℝ ↦ t * Real.sqrt (Real.log t) * Real.sqrt (Real.log (Real.log t)))) ∧
      ((fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop]
        (fun t : ℝ ↦ t * Real.sqrt (Real.log t) * Real.log (Real.log t))) :=
  ⟨(isBigO_norm_realOperator_sqrt_doubleLog S hS hK hg).trans_isLittleO
      isLittleO_doubleLogRate_half_genKreiss,
    (isBigO_norm_realOperator_sqrt_doubleLog S hS hK hg).trans_isLittleO
      isLittleO_doubleLogRate_half_miaBound⟩

/-- Strip-resolvent critical double-logarithmic semigroup growth bound ($\gamma = 1 / 2$): if
`0 < s₀`, `S.growthBound < (s₀ : EReal)`, and `‖(S.complexGenerator hS).resolvent z‖` is bounded on
`{z : ℂ | 0 < z.re ∧ z.re < s₀}` by
`(1 / z.re) * √(log (1 / z.re + 1)) * √(log (log (1 / z.re + exp 1)))`, then
`‖S.realOperator t‖ = O(t * √(log t) * √(log (log t)) / √(log (log (log t))))` as
$t \to \infty$. -/
theorem isBigO_norm_realOperator_sqrt_doubleLog_of_re_lt
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {s₀ : ℝ}
    (hs₀_pos : 0 < s₀) (hs₀_gt : S.growthBound < (s₀ : EReal))
    (hmem : {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet)
    (hbound : ∀ z : ℂ, 0 < z.re → z.re < s₀ →
      ‖(S.complexGenerator hS).resolvent z‖ ≤
        (1 / z.re) * Real.sqrt (Real.log (1 / z.re + 1)) *
          Real.sqrt (Real.log (Real.log (1 / z.re + Real.exp 1)))) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t * Real.sqrt (Real.log t) * Real.sqrt (Real.log (Real.log t)) /
        Real.sqrt (Real.log (Real.log (Real.log t)))) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_re_lt S hS hs₀_pos hs₀_gt
    (fun _ hs ↦ doubleLogRate_pos (γ := 1 / 2) hs) (doubleLogRate_monotoneOn (by norm_num))
    hmem (fun z hz hlt ↦ (hbound z hz hlt).trans_eq (doubleLogRate_one_half _).symm)).trans
    (by simpa only [kreissLambda_apply] using isBigO_kreissRatio_doubleLogRate_half)

/-- For $\gamma > 1 / 2$, `kreissLambda (doubleLogRate γ)` does not diverge to $+\infty$ as
$t \to \infty$ because $s \mapsto s / (\mathrm{doubleLogRate}\,\gamma\,s)^2$ is integrable on
$(2, \infty)$. -/
theorem not_tendsto_kreissLambda_doubleLogRate_gt_half_atTop {γ : ℝ} (hγ : 1 / 2 < γ) :
    ¬ Tendsto (kreissLambda (doubleLogRate γ)) atTop atTop := by
  rw [tendsto_kreissLambda_atTop_iff_not_integrableOn (fun _ hs ↦ doubleLogRate_pos hs)
    (doubleLogRate_monotoneOn (by linarith)), not_not]
  exact integrableOn_doubleLogRate_kreissIntegrand hγ

/-- For $\gamma > 1 / 2$, the unified Kreiss ratio
`doubleLogRate γ t / √(kreissLambda (doubleLogRate γ) t)` has exact asymptotic order
$\Theta(t \sqrt{\log t} (\log \log t)^\gamma)$ as $t \to \infty$. -/
theorem isTheta_div_sqrt_kreissLambda_doubleLogRate_gt_half {γ : ℝ} (hγ : 1 / 2 < γ) :
    (fun t : ℝ ↦ doubleLogRate γ t / Real.sqrt (kreissLambda (doubleLogRate γ) t)) =Θ[atTop]
      (fun t : ℝ ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ) :=
  isTheta_div_sqrt_kreissLambda_of_integrableOn (fun _ hs ↦ doubleLogRate_pos hs)
    (doubleLogRate_monotoneOn (by linarith)) (integrableOn_doubleLogRate_kreissIntegrand hγ)
    (doubleLogRate_isEquivalent γ).isTheta

/-- **Finer double-logarithmic semigroup growth bound ($\gamma > 1 / 2$ regime)**: if
$\gamma > 1 / 2$ and `S` satisfies `HasGeneralizedKreissBound (S.complexGenerator hS) g` with
`g =O[atTop] doubleLogRate γ`, then
`‖S.realOperator t‖ = O(t * √(log t) * (log (log t))^γ)` as $t \to \infty$. -/
theorem isBigO_norm_realOperator_doubleLogRate_gt_half (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {γ : ℝ} (hγ : 1 / 2 < γ) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] doubleLogRate γ) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_isBigO S hS hK
    (fun _ hs ↦ doubleLogRate_pos hs) (doubleLogRate_monotoneOn (by linarith)) hg).trans
    (by simpa only [kreissLambda_apply] using isBigO_kreissRatio_doubleLogRate_gt_half γ)

/-- For $\gamma > 1 / 2$, `‖S.realOperator t‖ = o(t * √(log t) * (log (log t))^(2 * γ))` under
`HasGeneralizedKreissBound (S.complexGenerator hS) g` with `g =O[atTop] doubleLogRate γ`. -/
theorem isLittleO_norm_realOperator_doubleLogRate_gt_half_miaBound
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {γ : ℝ} (hγ : 1 / 2 < γ)
    {g : ℝ → ℝ} (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hg : g =O[atTop] doubleLogRate γ) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop]
      (fun t : ℝ ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ (2 * γ)) :=
  (isBigO_norm_realOperator_doubleLogRate_gt_half S hS hγ hK hg).trans_isLittleO
    (isLittleO_doubleLogRate_gt_half_miaBound (by linarith))

/-- Strip-resolvent finer double-logarithmic semigroup growth bound ($\gamma > 1 / 2$): if
`0 < s₀`, `S.growthBound < (s₀ : EReal)`, $\gamma > 1 / 2$, and
`‖(S.complexGenerator hS).resolvent z‖ ≤ doubleLogRate γ (1 / z.re)` on
`{z : ℂ | 0 < z.re ∧ z.re < s₀}`, then
`‖S.realOperator t‖ = O(t * √(log t) * (log (log t))^γ)` as $t \to \infty$. -/
theorem isBigO_norm_realOperator_doubleLogRate_gt_half_of_re_lt
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {s₀ γ : ℝ}
    (hs₀_pos : 0 < s₀) (hs₀_gt : S.growthBound < (s₀ : EReal)) (hγ : 1 / 2 < γ)
    (hmem : {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet)
    (hbound : ∀ z : ℂ, 0 < z.re → z.re < s₀ →
      ‖(S.complexGenerator hS).resolvent z‖ ≤ doubleLogRate γ (1 / z.re)) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda_of_re_lt S hS hs₀_pos hs₀_gt
    (fun _ hs ↦ doubleLogRate_pos hs) (doubleLogRate_monotoneOn (by linarith)) hmem
    hbound).trans
    (by simpa only [kreissLambda_apply] using isBigO_kreissRatio_doubleLogRate_gt_half γ)

end FinerDoubleLogSuperLinear

/-! ### 4. Linear Standard-Kreiss Growth (`1 ≤ C`) -/

section LinearKreissGrowth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For $C \ge 1$, `kreissLambda (linearRate C)` satisfies $\Lambda(t) \sim (\log t) / C^2$ as
$t \to \infty$. -/
theorem isEquivalent_kreissLambda_linearRate {C : ℝ} (hC : 1 ≤ C) :
    kreissLambda (linearRate C) ~[atTop] (fun t : ℝ ↦ Real.log t / C ^ 2) := by
  rw [kreissLambda_eq_fun]
  exact isEquivalent_integral_linearRate hC

/-- Explicit linear-profile form of `isEquivalent_kreissLambda_linearRate` for `fun t ↦ C * t`
with $C \ge 1$. -/
theorem isEquivalent_kreissLambda_const_mul {C : ℝ} (hC : 1 ≤ C) :
    kreissLambda (fun t : ℝ ↦ C * t) ~[atTop] (fun t : ℝ ↦ Real.log t / C ^ 2) :=
  linearRate_def C ▸ isEquivalent_kreissLambda_linearRate hC

/-- For $C \ge 1$, `kreissLambda (linearRate C)` diverges to $+\infty$ as $t \to \infty$. -/
theorem tendsto_kreissLambda_linearRate_atTop {C : ℝ} (hC : 1 ≤ C) :
    Tendsto (kreissLambda (linearRate C)) atTop atTop := by
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hC)
  exact tendsto_atTop_of_isEquivalent (isEquivalent_kreissLambda_linearRate hC)
    (Real.tendsto_log_atTop.atTop_div_const hC2)

/-- For $C \ge 1$, the linear Kreiss integrand $s \mapsto s / (C s)^2$ is not integrable on
$(2, \infty)$. -/
theorem not_integrableOn_linearRate_kreissIntegrand {C : ℝ} (hC : 1 ≤ C) :
    ¬ IntegrableOn (fun s : ℝ ↦ s / (linearRate C s) ^ 2) (Set.Ioi 2) :=
  (tendsto_kreissLambda_atTop_iff_not_integrableOn
    (fun _ hs ↦ linearRate_pos (zero_lt_one.trans_le hC) hs)
    (linearRate_monotoneOn (zero_le_one.trans hC))).mp
    (tendsto_kreissLambda_linearRate_atTop hC)

/-- **Linear standard-Kreiss semigroup growth bound (`linearRate C`)**: if $1 \le C$ and `S`
satisfies `HasGeneralizedKreissBound (S.complexGenerator hS) (linearRate C)`, then
`‖S.realOperator t‖ = O(t / √(log t))` as $t \to \infty$. -/
theorem isBigO_norm_realOperator_linearRate (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {C : ℝ} (hC : 1 ≤ C)
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) (linearRate C)) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t / Real.sqrt (Real.log t)) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda S hS hK).trans
    (by simpa only [kreissLambda_apply] using isBigO_kreissRatio_linearRate hC)

/-- Specialization of `isBigO_norm_realOperator_linearRate` to `HasStandardKreissBound`. -/
theorem isBigO_norm_realOperator_linearRate_of_hasStandardKreissBound
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {C : ℝ}
    (hK : HasStandardKreissBound (S.complexGenerator hS) C) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t / Real.sqrt (Real.log t)) :=
  isBigO_norm_realOperator_linearRate S hS hK.one_le
    (linearRate_def C ▸ hK.hasGeneralizedKreissBound)

/-- Strict improvement `‖S.realOperator t‖ = o(t)` over linear growth under `linearRate C`
($C \ge 1$). -/
theorem isLittleO_norm_realOperator_linearRate_id (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {C : ℝ} (hC : 1 ≤ C)
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) (linearRate C)) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop] (fun t : ℝ ↦ t) :=
  (isBigO_norm_realOperator_linearRate S hS hC hK).trans_isLittleO isLittleO_linearRate_kreiss_id

end LinearKreissGrowth

/-! ### 5. Genuine Infinite-Dimensional Hilbert-Space Semigroup Witnesses -/

section InfiniteDimWitnesses

/-- Infinite-dimensional complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C}) \oplus_2
\ell^2(\mathbb{N}, \mathbb{C})$ equipped with the $L^2$ product norm and inner product. -/
abbrev Ell2BlockHilbert : Type :=
  WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)

/-- The complex Hilbert space `Ell2BlockHilbert` is genuinely infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_ell2BlockHilbert :
    ¬ FiniteDimensional ℂ Ell2BlockHilbert := by
  let v : ℕ → Ell2BlockHilbert := fun n ↦ WithLp.toLp 2 (lp.single 2 n (1 : ℂ), 0)
  have horth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [WithLp.prod_inner_apply]
    simp only [v, inner_zero_right, add_zero, lp.inner_single_left]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, lp.single_apply]
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite v horth.linearIndependent

private lemma exp_smul_of_sq_eq_zero_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E} (hB : B * B = 0) (t : ℝ) : NormedSpace.exp (t • B) = 1 + t • B := by
  have hpow : ∀ n : ℕ, 2 ≤ n → (t • B) ^ n = 0 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_two, smul_mul_smul_comm, hB, smul_zero, zero_mul]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hvanish : ∀ n ∉ Finset.range 2, ((n.factorial : ℝ)⁻¹ • (t • B) ^ n) = 0 := fun n hn ↦ by
    rw [hpow n (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hn)), smul_zero]
  rw [tsum_eq_sum hvanish]
  simp [Finset.sum_range_succ, pow_zero, pow_one, Nat.factorial]

section GeneralBlockShift

private lemma withLp_prod_ext {K : Type*} {u v : WithLp 2 (K × K)}
    (h₁ : u.fst = v.fst) (h₂ : u.snd = v.snd) : u = v :=
  WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)

private def blockShiftCLM (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    WithLp 2 (K × K) →L[ℂ] WithLp 2 (K × K) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ K K).symm : K × K →L[ℂ] WithLp 2 (K × K)).comp
    (((ContinuousLinearMap.snd ℂ K K).prod (0 : K × K →L[ℂ] K)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ K K : WithLp 2 (K × K) →L[ℂ] K × K))

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

@[simp]
private lemma blockShiftCLM_fst (p : WithLp 2 (K × K)) :
    (blockShiftCLM K p).fst = p.snd := rfl

@[simp]
private lemma blockShiftCLM_snd (p : WithLp 2 (K × K)) :
    (blockShiftCLM K p).snd = 0 := rfl

private lemma norm_blockShiftCLM_le_one : ‖blockShiftCLM K‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg p),
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [blockShiftCLM_fst, blockShiftCLM_snd, norm_zero, zero_pow two_ne_zero, add_zero]
  exact le_add_of_nonneg_left (sq_nonneg ‖p.fst‖)

private lemma conjugated_blockShift_props {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : WithLp 2 (K × K) ≃ₗᵢ[ℂ] H) :
    let B : H →L[ℂ] H :=
      (e.toContinuousLinearEquiv : WithLp 2 (K × K) →L[ℂ] H).comp
        ((blockShiftCLM K).comp (e.symm.toContinuousLinearEquiv : H →L[ℂ] WithLp 2 (K × K)))
    (∀ x : H, B (B x) = 0) ∧ ‖B‖ ≤ 1 := by
  intro B
  refine ⟨fun x ↦ ?_, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_⟩
  · change e (blockShiftCLM K (e.symm (e (blockShiftCLM K (e.symm x))))) = 0
    rw [e.symm_apply_apply, show blockShiftCLM K (blockShiftCLM K (e.symm x)) = 0 from
      withLp_prod_ext (by simp) (by simp), map_zero]
  · rw [one_mul]
    change ‖e (blockShiftCLM K (e.symm x))‖ ≤ ‖x‖
    rw [e.norm_map]
    exact ((blockShiftCLM K).le_opNorm (e.symm x)).trans
      ((mul_le_mul_of_nonneg_right norm_blockShiftCLM_le_one (norm_nonneg _)).trans_eq
        (by rw [one_mul, e.symm.norm_map]))

private lemma opNorm_smul_id_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {w : ℂ} {r : ℝ} (hr : 0 < r) (hrw : r ≤ ‖w‖) :
    ‖w⁻¹ • ContinuousLinearMap.id ℂ H‖ ≤ 1 / r := by
  calc ‖w⁻¹ • ContinuousLinearMap.id ℂ H‖
      ≤ ‖w⁻¹‖ * ‖ContinuousLinearMap.id ℂ H‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ ‖w‖⁻¹ * 1 := by
        rw [norm_inv]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
    _ = 1 / ‖w‖ := by ring
    _ ≤ 1 / r := one_div_le_one_div_of_le hr hrw

private lemma exists_unbounded_blockShift_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : WithLp 2 (K × K) ≃ₗᵢ[ℂ] H)
    (u₀ : K) (hu₀ : ‖u₀‖ = 1) :
    ∃ (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear),
      HasGeneralizedKreissBound (S.complexGenerator hS) (fun s : ℝ ↦ s + s ^ 2) ∧
      MonotoneOn (fun s : ℝ ↦ (s + s ^ 2) / s) (Set.Ioi 0) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ ‖S.realOperator t‖) ∧
      Tendsto (fun t : ℝ ↦ ‖S.realOperator t‖) atTop atTop := by
  let B : H →L[ℂ] H :=
    (e.toContinuousLinearEquiv : WithLp 2 (K × K) →L[ℂ] H).comp
      ((blockShiftCLM K).comp (e.symm.toContinuousLinearEquiv : H →L[ℂ] WithLp 2 (K × K)))
  obtain ⟨hB_sq_c, hB_norm_le⟩ := conjugated_blockShift_props e
  let S : StronglyContinuousSemigroup H :=
    StronglyContinuousSemigroup.ofBounded (B.restrictScalars ℝ)
  have hB_sq : (B.restrictScalars ℝ) * (B.restrictScalars ℝ) = 0 := by ext x : 1; exact hB_sq_c x
  have hS_apply : ∀ (t : ℝ≥0) (x : H), S t x = x + (t : ℝ) • B x := fun t x ↦ by
    rw [StronglyContinuousSemigroup.ofBounded_apply, exp_smul_of_sq_eq_zero_real hB_sq (t : ℝ)]; rfl
  have hS : S.IsComplexLinear := by
    rw [StronglyContinuousSemigroup.isComplexLinear_iff]
    intro t z x
    rw [hS_apply, hS_apply, map_smul, smul_add, smul_comm (t : ℝ) z]
  let A_lin : H →ₗ[ℂ] H := B
  have hgen_eq : S.complexGenerator hS = A_lin.toPMap ⊤ :=
    S.complexGenerator_eq_of_generator_eq_restrictScalars hS <| by
      rw [StronglyContinuousSemigroup.ofBounded_generator]
      refine LinearPMap.ext (by ext x; simp) fun x _ _ ↦ ?_
      rw [LinearPMap.restrictScalars_apply]; rfl
  have hkreiss : HasGeneralizedKreissBound (S.complexGenerator hS) (fun s : ℝ ↦ s + s ^ 2) := by
    rw [hgen_eq, hasGeneralizedKreissBound_iff]
    let R : ℂ → H →L[ℂ] H := fun z ↦ z⁻¹ • ContinuousLinearMap.id ℂ H + (z⁻¹ ^ 2) • B
    have hisRes : ∀ z : ℂ, 0 < z.re → LinearPMap.IsResolventAt (A_lin.toPMap ⊤) z (R z) :=
      fun z hz ↦ by
        have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0] at hz; norm_num at hz
        refine ⟨fun _ ↦ Submodule.mem_top, fun x ↦ ?_, fun ⟨x, _⟩ ↦ ?_⟩
        · change z • (z⁻¹ • x + (z⁻¹ ^ 2) • B x) - B (z⁻¹ • x + (z⁻¹ ^ 2) • B x) = x
          rw [map_add, map_smul, map_smul, hB_sq_c, smul_zero, add_zero, smul_add, smul_smul,
            smul_smul, mul_inv_cancel₀ hz_ne, one_smul, show z * z⁻¹ ^ 2 = z⁻¹ by field_simp,
            add_sub_cancel_right]
        · change z⁻¹ • (z • x - B x) + (z⁻¹ ^ 2) • B (z • x - B x) = x
          rw [map_sub, map_smul, hB_sq_c, sub_zero, smul_sub, smul_smul, smul_smul,
            inv_mul_cancel₀ hz_ne, one_smul, show z⁻¹ ^ 2 * z = z⁻¹ by field_simp, sub_add_cancel]
    refine ⟨fun s hs ↦ by positivity,
      fun a ha b _ hab ↦ add_le_add hab (pow_le_pow_left₀ ha.out.le hab 2),
      fun z hz ↦ (hisRes z hz).mem_resolventSet, fun z hz ↦ ?_⟩
    rw [LinearPMap.resolvent_eq_of_isResolventAt (hisRes z hz)]
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    have h2 : ‖(z⁻¹ ^ 2) • B‖ ≤ (1 / z.re) ^ 2 := by
      calc ‖(z⁻¹ ^ 2) • B‖ ≤ ‖z⁻¹ ^ 2‖ * ‖B‖ := ContinuousLinearMap.opNorm_smul_le _ _
        _ ≤ (‖z‖⁻¹ ^ 2) * 1 := by
            rw [norm_pow, norm_inv]
            exact mul_le_mul_of_nonneg_left hB_norm_le (by positivity)
        _ = (1 / ‖z‖) ^ 2 := by ring
        _ ≤ (1 / z.re) ^ 2 := pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hz hre) 2
    exact (norm_add_le _ _).trans (add_le_add (opNorm_smul_id_le hz hre) h2)
  have hh_mono : MonotoneOn (fun s : ℝ ↦ (s + s ^ 2) / s) (Set.Ioi 0) := fun a ha b hb hab ↦ by
    dsimp only
    have ha_eq : (a + a ^ 2) / a = 1 + a := by field_simp [ha.out.ne']
    have hb_eq : (b + b ^ 2) / b = 1 + b := by field_simp [hb.out.ne']
    linarith
  have hgrowth : ∀ t : ℝ, 0 ≤ t → t ≤ ‖S.realOperator t‖ := fun t ht ↦ by
    let p₂ : WithLp 2 (K × K) := WithLp.toLp 2 (0, u₀)
    have hx₂_norm : ‖e p₂‖ = 1 := by
      have hsq : ‖p₂‖ ^ 2 = 1 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [p₂, hu₀]
      rw [e.norm_map]; nlinarith [norm_nonneg p₂]
    have hval : S.realOperator t (e p₂) = e (WithLp.toLp 2 ((t : ℂ) • u₀, u₀)) := by
      rw [S.realOperator_def, hS_apply, Real.coe_toNNReal t ht]
      change e p₂ + t • e (blockShiftCLM K (e.symm (e p₂))) = _
      rw [e.symm_apply_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), ← map_smul, ← map_add]
      exact congrArg e (withLp_prod_ext (by simp [p₂]) (by simp [p₂]))
    have himg_sq : t ^ 2 ≤ ‖S.realOperator t (e p₂)‖ ^ 2 := by
      rw [hval, e.norm_map, WithLp.prod_norm_sq_eq_of_L2]
      change t ^ 2 ≤ ‖(t : ℂ) • u₀‖ ^ 2 + ‖u₀‖ ^ 2
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht, hu₀, mul_one, one_pow]; linarith
    have hop := (S.realOperator t).le_opNorm (e p₂)
    rw [hx₂_norm, mul_one] at hop
    exact ((sq_le_sq₀ ht (norm_nonneg _)).mp himg_sq).trans hop
  exact ⟨S, hS, hkreiss, hh_mono, hgrowth,
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono hgrowth) tendsto_id⟩

private lemma exists_damped_blockShift_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : WithLp 2 (K × K) ≃ₗᵢ[ℂ] H)
    (u₀ : K) (hu₀ : ‖u₀‖ = 1) :
    ∃ (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear),
      HasStandardKreissBound (S.complexGenerator hS) 5 ∧
      Tendsto (kreissLambda (fun s : ℝ ↦ 5 * s)) atTop atTop ∧
      ¬ IntegrableOn (fun s : ℝ ↦ s / (5 * s) ^ 2) (Set.Ioi 2) ∧
      (∃ t : ℝ, 0 < t ∧ 1 < ‖S.realOperator t‖) ∧
      1 < ‖S.realOperator (1 / 2)‖ ∧
      ¬ HasStandardKreissBound (S.complexGenerator hS) 1 := by
  let B : H →L[ℂ] H :=
    (e.toContinuousLinearEquiv : WithLp 2 (K × K) →L[ℂ] H).comp
      ((blockShiftCLM K).comp (e.symm.toContinuousLinearEquiv : H →L[ℂ] WithLp 2 (K × K)))
  obtain ⟨hB_sq_c, hB_norm_le⟩ := conjugated_blockShift_props e
  let B₀ : H →L[ℂ] H := (4 : ℂ) • B
  let S₀ : StronglyContinuousSemigroup H :=
    StronglyContinuousSemigroup.ofBounded (B₀.restrictScalars ℝ)
  let S : StronglyContinuousSemigroup H := S₀.expShift 1
  have hB₀_sq : (B₀.restrictScalars ℝ) * (B₀.restrictScalars ℝ) = 0 := by
    ext x : 1
    change (4 : ℂ) • B ((4 : ℂ) • B x) = 0
    rw [map_smul, hB_sq_c x, smul_zero, smul_zero]
  have hS₀_apply : ∀ (t : ℝ≥0) (x : H), S₀ t x = x + (t : ℝ) • B₀ x := fun t x ↦ by
    rw [StronglyContinuousSemigroup.ofBounded_apply, exp_smul_of_sq_eq_zero_real hB₀_sq (t : ℝ)]
    rfl
  have hS : S.IsComplexLinear := by
    rw [StronglyContinuousSemigroup.isComplexLinear_iff]
    intro t z x
    simp only [S, StronglyContinuousSemigroup.expShift_apply_apply, hS₀_apply, map_smul]
    rw [smul_comm (t : ℝ) z, ← smul_add, smul_comm (Real.exp (-(1 * (t : ℝ)))) z]
  let A_lin : H →ₗ[ℂ] H := (B₀ - ContinuousLinearMap.id ℂ H : H →L[ℂ] H)
  have hgen_eq : S.complexGenerator hS = A_lin.toPMap ⊤ := by
    refine S.complexGenerator_eq_of_generator_eq_restrictScalars hS ?_
    rw [StronglyContinuousSemigroup.generator_expShift,
      StronglyContinuousSemigroup.ofBounded_generator]
    refine LinearPMap.ext (by ext x; simp [LinearPMap.subScalar_domain]) fun x _ _ ↦ ?_
    rw [LinearPMap.subScalar_apply, LinearPMap.restrictScalars_apply]
    simp [A_lin, one_smul, sub_eq_add_neg, add_comm]
  have hstd5 : HasStandardKreissBound (S.complexGenerator hS) 5 := by
    rw [hgen_eq, hasStandardKreissBound_iff_norm_resolvent_le]
    let R : ℂ → H →L[ℂ] H := fun z ↦
      (z + 1)⁻¹ • ContinuousLinearMap.id ℂ H + ((4 : ℂ) * (z + 1)⁻¹ ^ 2) • B
    have hisRes : ∀ z : ℂ, 0 < z.re → LinearPMap.IsResolventAt (A_lin.toPMap ⊤) z (R z) :=
      fun z hz ↦ by
        have hz1_re : 1 < (z + 1).re := by simp; linarith
        have hz1_ne : z + 1 ≠ 0 := fun h0 ↦ by rw [h0] at hz1_re; norm_num at hz1_re
        have hc1 : z * (z + 1)⁻¹ + (z + 1)⁻¹ = (1 : ℂ) := by field_simp [hz1_ne]
        have hc2 : z * ((4 : ℂ) * (z + 1)⁻¹ ^ 2) - (4 : ℂ) * (z + 1)⁻¹ +
            (4 : ℂ) * (z + 1)⁻¹ ^ 2 = 0 := by field_simp [hz1_ne]; ring
        have hd1 : (z + 1)⁻¹ * z + (z + 1)⁻¹ = (1 : ℂ) := by field_simp [hz1_ne]
        have hd2 : -((z + 1)⁻¹ * (4 : ℂ)) + ((4 : ℂ) * (z + 1)⁻¹ ^ 2) * z +
            (4 : ℂ) * (z + 1)⁻¹ ^ 2 = 0 := by field_simp [hz1_ne]; ring
        refine ⟨fun _ ↦ Submodule.mem_top, fun x ↦ ?_, fun ⟨x, _⟩ ↦ ?_⟩
        · change z • ((z + 1)⁻¹ • x + ((4 : ℂ) * (z + 1)⁻¹ ^ 2) • B x) -
            ((4 : ℂ) • B ((z + 1)⁻¹ • x + ((4 : ℂ) * (z + 1)⁻¹ ^ 2) • B x) -
              ((z + 1)⁻¹ • x + ((4 : ℂ) * (z + 1)⁻¹ ^ 2) • B x)) = x
          rw [map_add, map_smul, map_smul, hB_sq_c, smul_zero, add_zero]
          calc z • ((z + 1)⁻¹ • x + ((4 : ℂ) * (z + 1)⁻¹ ^ 2) • B x) -
                ((4 : ℂ) • (z + 1)⁻¹ • B x -
                  ((z + 1)⁻¹ • x + ((4 : ℂ) * (z + 1)⁻¹ ^ 2) • B x))
              = (z * (z + 1)⁻¹ + (z + 1)⁻¹) • x +
                  (z * ((4 : ℂ) * (z + 1)⁻¹ ^ 2) - (4 : ℂ) * (z + 1)⁻¹ +
                    (4 : ℂ) * (z + 1)⁻¹ ^ 2) • B x := by
                simp only [smul_add, smul_smul, add_smul, sub_smul]; abel
            _ = x := by rw [hc1, hc2, one_smul, zero_smul, add_zero]
        · change (z + 1)⁻¹ • (z • x - ((4 : ℂ) • B x - x)) +
            ((4 : ℂ) * (z + 1)⁻¹ ^ 2) • B (z • x - ((4 : ℂ) • B x - x)) = x
          rw [map_sub, map_sub, map_smul, map_smul, hB_sq_c, smul_zero, zero_sub, sub_neg_eq_add]
          calc (z + 1)⁻¹ • (z • x - ((4 : ℂ) • B x - x)) +
                ((4 : ℂ) * (z + 1)⁻¹ ^ 2) • (z • B x + B x)
              = ((z + 1)⁻¹ * z + (z + 1)⁻¹) • x +
                  (-((z + 1)⁻¹ * (4 : ℂ)) + ((4 : ℂ) * (z + 1)⁻¹ ^ 2) * z +
                    (4 : ℂ) * (z + 1)⁻¹ ^ 2) • B x := by
                simp only [smul_sub, smul_add, smul_smul, add_smul, neg_smul]; abel
            _ = x := by rw [hd1, hd2, one_smul, zero_smul, add_zero]
    refine ⟨by norm_num, fun z hz ↦ (hisRes z hz).mem_resolventSet, fun z hz ↦ ?_⟩
    rw [LinearPMap.resolvent_eq_of_isResolventAt (hisRes z hz)]
    have hz1_re : z.re + 1 ≤ ‖z + 1‖ := by simpa using Complex.re_le_norm (z + 1)
    have h2 : ‖((4 : ℂ) * (z + 1)⁻¹ ^ 2) • B‖ ≤ 4 / z.re := by
      calc ‖((4 : ℂ) * (z + 1)⁻¹ ^ 2) • B‖
          ≤ ‖(4 : ℂ) * (z + 1)⁻¹ ^ 2‖ * ‖B‖ := ContinuousLinearMap.opNorm_smul_le _ _
        _ ≤ (4 * (‖z + 1‖ ^ 2)⁻¹) * 1 := by
            rw [norm_mul, Complex.norm_ofNat, norm_pow, norm_inv, inv_pow]
            exact mul_le_mul_of_nonneg_left hB_norm_le (by positivity)
        _ = 4 / ‖z + 1‖ ^ 2 := by ring
        _ ≤ 4 / z.re := div_le_div_of_nonneg_left (by norm_num) hz (by nlinarith)
    calc ‖(z + 1)⁻¹ • ContinuousLinearMap.id ℂ H + ((4 : ℂ) * (z + 1)⁻¹ ^ 2) • B‖
        ≤ ‖(z + 1)⁻¹ • ContinuousLinearMap.id ℂ H‖ +
            ‖((4 : ℂ) * (z + 1)⁻¹ ^ 2) • B‖ := norm_add_le _ _
      _ ≤ 1 / z.re + 4 / z.re := add_le_add (opNorm_smul_id_le hz (by linarith)) h2
      _ = 5 / z.re := by ring
  have hΛ_top : Tendsto (kreissLambda (fun s : ℝ ↦ 5 * s)) atTop atTop :=
    linearRate_def 5 ▸ tendsto_kreissLambda_linearRate_atTop (by norm_num)
  have hnot_int : ¬ IntegrableOn (fun s : ℝ ↦ s / (5 * s) ^ 2) (Set.Ioi 2) := by
    simpa only [linearRate_apply] using
      not_integrableOn_linearRate_kreissIntegrand (C := 5) (by norm_num)
  have hnorm_gt1 : 1 < ‖S.realOperator (1 / 2)‖ := by
    let p₂ : WithLp 2 (K × K) := WithLp.toLp 2 (0, u₀)
    have hx₂_norm : ‖e p₂‖ = 1 := by
      have hsq : ‖p₂‖ ^ 2 = 1 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [p₂, hu₀]
      rw [e.norm_map]; nlinarith [norm_nonneg p₂]
    have hval : S.realOperator (1 / 2) (e p₂) =
        Real.exp (-(1 / 2 : ℝ)) • e (WithLp.toLp 2 ((2 : ℂ) • u₀, u₀)) := by
      have ht_coe : ((1 / 2 : ℝ).toNNReal : ℝ) = 1 / 2 := Real.coe_toNNReal _ (by norm_num)
      rw [S.realOperator_def, StronglyContinuousSemigroup.expShift_apply_apply, hS₀_apply,
        ht_coe, one_mul]
      congr 1
      change e p₂ + (1 / 2 : ℝ) • ((4 : ℂ) • e (blockShiftCLM K (e.symm (e p₂)))) = _
      have hsmul2 : (1 / 2 : ℝ) • ((4 : ℂ) • e (blockShiftCLM K p₂)) =
          e ((2 : ℂ) • blockShiftCLM K p₂) := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← map_smul]
        congr 2; push_cast; norm_num
      rw [e.symm_apply_apply, hsmul2, ← map_add]
      exact congrArg e (withLp_prod_ext (by simp [p₂]) (by simp [p₂]))
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hv_sq : ‖e (WithLp.toLp 2 ((2 : ℂ) • u₀, u₀))‖ ^ 2 = 5 := by
      rw [e.norm_map, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(2 : ℂ) • u₀‖ ^ 2 + ‖u₀‖ ^ 2 = 5
      rw [norm_smul, Complex.norm_ofNat, hu₀, mul_one]; norm_num
    have himg_sq : (5 / 4 : ℝ) ≤ ‖S.realOperator (1 / 2) (e p₂)‖ ^ 2 := by
      rw [hval, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, hv_sq]; nlinarith
    have hop := (S.realOperator (1 / 2)).le_opNorm (e p₂)
    rw [hx₂_norm, mul_one] at hop
    exact (by nlinarith [norm_nonneg (S.realOperator (1 / 2) (e p₂))] :
      1 < ‖S.realOperator (1 / 2) (e p₂)‖).trans_le hop
  exact ⟨S, hS, hstd5, hΛ_top, hnot_int, ⟨1 / 2, by norm_num, hnorm_gt1⟩, hnorm_gt1,
    fun hstd1 ↦ hnorm_gt1.not_ge
      (norm_realOperator_le_one_of_hasStandardKreissBound_one S hS hstd1 (by norm_num))⟩

end GeneralBlockShift

/-- Two-dimensional damped Jordan block witness on `WithLp 2 (ℂ × ℂ)` satisfying the standard
Kreiss condition with constant `5`, having non-integrable Kreiss integrand on `(2, ∞)`, yet
attaining `1 < ‖S.realOperator (1 / 2)‖` and failing the contraction Kreiss bound at `C = 1`. -/
theorem dampedJordanWithLp_standardKreiss_witness :
    ∃ (S : StronglyContinuousSemigroup (WithLp 2 (ℂ × ℂ))) (hS : S.IsComplexLinear),
      HasStandardKreissBound (S.complexGenerator hS) 5 ∧
      ¬ IntegrableOn (fun s : ℝ ↦ s / (5 * s) ^ 2) (Set.Ioi 2) ∧
      1 < ‖S.realOperator (1 / 2)‖ ∧
      ¬ HasStandardKreissBound (S.complexGenerator hS) 1 := by
  obtain ⟨S, hS, h5, _, hnot_int, _, hgt1, hnot1⟩ :=
    exists_damped_blockShift_witness (LinearIsometryEquiv.refl ℂ (WithLp 2 (ℂ × ℂ)))
      (1 : ℂ) norm_one
  exact ⟨S, hS, h5, hnot_int, hgt1, hnot1⟩

private lemma isEquivalent_add_sq_powerRate_two :
    (fun s : ℝ ↦ s + s ^ 2) ~[atTop] powerRate 2 := by
  have hlim : Tendsto (fun s : ℝ ↦ s⁻¹ + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := (1 : ℝ)))
  refine isEquivalent_of_tendsto_one (hlim.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  dsimp only [Pi.div_apply]
  rw [powerRate_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [hs.ne']

private lemma isBigO_add_sq_powerRate_of_two_le {α : ℝ} (hα : 2 ≤ α) :
    (fun s : ℝ ↦ s + s ^ 2) =O[atTop] powerRate α := by
  refine isEquivalent_add_sq_powerRate_two.isBigO.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  rw [Real.norm_of_nonneg (powerRate_pos hs_pos).le, Real.norm_of_nonneg (powerRate_pos hs_pos).le,
    one_mul, powerRate_apply, powerRate_apply]
  exact Real.rpow_le_rpow_of_exponent_le hs hα

/-- **Infinite-dimensional unbounded generalized-Kreiss semigroup witness**: on the
infinite-dimensional complex Hilbert space
`Ell2BlockHilbert = WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)`, there exists a
complex-linear $C_0$-semigroup `S` with `S.growthBound ≤ 0` satisfying `HasGeneralizedKreissBound`
for the quadratic super-linear profile $g(s) = s + s^2 \sim s^2$, growing unboundedly with
$t \le \|T(t)\|$ for all $t \ge 0$ and $\|T(t)\| \to +\infty$, satisfying both
$\|T(t)\| = O(t^2)$ and $\|T(t)\| = o(t^3 / \sqrt{\log t})$, and satisfying the strip resolvent
bound `‖(S.complexGenerator hS).resolvent z‖ ≤ powerRate 3 (1 / z.re)` on `0 < z.re < 1 / 2`. -/
theorem infiniteDim_unbounded_generalizedKreiss_witness :
    ¬ FiniteDimensional ℂ Ell2BlockHilbert ∧
    ∃ (S : StronglyContinuousSemigroup Ell2BlockHilbert) (hS : S.IsComplexLinear),
      HasGeneralizedKreissBound (S.complexGenerator hS) (fun s : ℝ ↦ s + s ^ 2) ∧
      S.growthBound ≤ 0 ∧
      ((fun s : ℝ ↦ s + s ^ 2) ~[atTop] powerRate 2) ∧
      ((fun s : ℝ ↦ s + s ^ 2) =O[atTop] powerRate 2) ∧
      MonotoneOn (fun s : ℝ ↦ (s + s ^ 2) / s) (Set.Ioi 0) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ ‖S.realOperator t‖) ∧
      Tendsto (fun t : ℝ ↦ ‖S.realOperator t‖) atTop atTop ∧
      ((fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ (2 : ℝ))) ∧
      ((fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop]
        (fun t : ℝ ↦ t ^ (3 : ℝ) / Real.sqrt (Real.log t))) ∧
      {z : ℂ | 0 < z.re ∧ z.re < 1 / 2} ⊆ (S.complexGenerator hS).resolventSet ∧
      ∀ z : ℂ, 0 < z.re → z.re < 1 / 2 →
        ‖(S.complexGenerator hS).resolvent z‖ ≤ powerRate 3 (1 / z.re) := by
  obtain ⟨S, hS, hK, hmono, hlow, htop⟩ :=
    exists_unbounded_blockShift_witness (H := Ell2BlockHilbert)
      (LinearIsometryEquiv.refl ℂ Ell2BlockHilbert) (lp.single 2 0 (1 : ℂ)) (by simp)
  have heq2 : (fun s : ℝ ↦ s + s ^ 2) ~[atTop] powerRate 2 := isEquivalent_add_sq_powerRate_two
  have hO2 : (fun s : ℝ ↦ s + s ^ 2) =O[atTop] powerRate 2 := heq2.isBigO
  have hmia := isLittleO_norm_realOperator_powerRate_miaBound S hS (by norm_num : (1 : ℝ) < 2)
    hK hO2
  rw [show (2 : ℝ) * 2 - 1 = 3 by norm_num] at hmia
  refine ⟨not_finiteDimensional_ell2BlockHilbert, S, hS, hK,
    growthBound_le_zero_of_hasGeneralizedKreissBound S hS hK, heq2, hO2, hmono, hlow, htop,
    isBigO_norm_realOperator_powerRate S hS (by norm_num : (1 : ℝ) < 2) hK hO2, hmia,
    fun _ hz ↦ hK.mem_resolventSet hz.1, fun z hz hlt ↦ ?_⟩
  have ht2 : 2 < 1 / z.re := by
    rw [show (2 : ℝ) = 1 / (1 / 2) by norm_num]
    exact one_div_lt_one_div_of_lt hz hlt
  refine (hK.norm_resolvent_le hz).trans ?_
  rw [powerRate_apply, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  nlinarith

/-- **Infinite-dimensional unbounded power-rate semigroup witness ($\alpha \ge 2$)**: for every
$\alpha \ge 2$, there exists on `Ell2BlockHilbert` a complex-linear $C_0$-semigroup `S` growing
unboundedly ($t \le \|T(t)\|$ and $\|T(t)\| \to +\infty$) whose generator satisfies
`HasGeneralizedKreissBound` with a profile $g = O(t^\alpha)$, yielding $\|T(t)\| = O(t^\alpha)$
and $\|T(t)\| = o(t^{2\alpha - 1} / \sqrt{\log t})$. -/
theorem infiniteDim_unbounded_powerRate_witness {α : ℝ} (hα : 2 ≤ α) :
    ¬ FiniteDimensional ℂ Ell2BlockHilbert ∧
    ∃ (S : StronglyContinuousSemigroup Ell2BlockHilbert) (hS : S.IsComplexLinear),
      HasGeneralizedKreissBound (S.complexGenerator hS) (fun s : ℝ ↦ s + s ^ 2) ∧
      ((fun s : ℝ ↦ s + s ^ 2) =O[atTop] powerRate α) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ ‖S.realOperator t‖) ∧
      Tendsto (fun t : ℝ ↦ ‖S.realOperator t‖) atTop atTop ∧
      ((fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ α)) ∧
      ((fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop]
        (fun t : ℝ ↦ t ^ (2 * α - 1) / Real.sqrt (Real.log t))) := by
  obtain ⟨S, hS, hK, _, hlow, htop⟩ :=
    exists_unbounded_blockShift_witness (H := Ell2BlockHilbert)
      (LinearIsometryEquiv.refl ℂ Ell2BlockHilbert) (lp.single 2 0 (1 : ℂ)) (by simp)
  have hOα := isBigO_add_sq_powerRate_of_two_le hα
  have hα1 : 1 < α := by linarith
  exact ⟨not_finiteDimensional_ell2BlockHilbert, S, hS, hK, hOα, hlow, htop,
    isBigO_norm_realOperator_powerRate S hS hα1 hK hOα,
    isLittleO_norm_realOperator_powerRate_miaBound S hS hα1 hK hOα⟩

/-- **Infinite-dimensional non-contractive standard-Kreiss semigroup witness**: on the
infinite-dimensional complex Hilbert space `Ell2BlockHilbert`, there exists a complex-linear
$C_0$-semigroup `S` satisfying the standard Kreiss condition with constant $C = 5 > 1$, with
divergent `kreissLambda (fun s ↦ 5 * s)` and non-integrable Kreiss integrand on $(2, \infty)$, yet
satisfying $1 < \|T(1 / 2)\|$ and failing the contraction Kreiss bound at $C = 1$. -/
theorem infiniteDim_nonContractive_standardKreiss_witness :
    ¬ FiniteDimensional ℂ Ell2BlockHilbert ∧
    ∃ (S : StronglyContinuousSemigroup Ell2BlockHilbert) (hS : S.IsComplexLinear),
      HasStandardKreissBound (S.complexGenerator hS) 5 ∧
      Tendsto (kreissLambda (fun s : ℝ ↦ 5 * s)) atTop atTop ∧
      ¬ IntegrableOn (fun s : ℝ ↦ s / (5 * s) ^ 2) (Set.Ioi 2) ∧
      (∃ t : ℝ, 0 < t ∧ 1 < ‖S.realOperator t‖) ∧
      1 < ‖S.realOperator (1 / 2)‖ ∧
      ¬ HasStandardKreissBound (S.complexGenerator hS) 1 :=
  ⟨not_finiteDimensional_ell2BlockHilbert,
    exists_damped_blockShift_witness (H := Ell2BlockHilbert)
      (LinearIsometryEquiv.refl ℂ Ell2BlockHilbert) (lp.single 2 0 (1 : ℂ)) (by simp)⟩

private lemma infiniteDim_nonContractive_profile_witness {g₀ : ℝ → ℝ}
    (hg₀_mono : MonotoneOn g₀ (Set.Ioi 0))
    {T₀ : ℝ} (hT₀_pos : 0 < T₀) (hT₀ : ∀ t : ℝ, T₀ ≤ t → 5 * t ≤ g₀ t) :
    ¬ FiniteDimensional ℂ Ell2BlockHilbert ∧
    ∃ (S : StronglyContinuousSemigroup Ell2BlockHilbert) (hS : S.IsComplexLinear),
      1 < ‖S.realOperator (1 / 2)‖ ∧
      S.growthBound ≤ 0 ∧
      HasGeneralizedKreissBound (S.complexGenerator hS) (fun s : ℝ ↦ max (5 * s) (g₀ s)) ∧
      ((fun s : ℝ ↦ max (5 * s) (g₀ s)) =ᶠ[atTop] g₀) ∧
      ((fun s : ℝ ↦ max (5 * s) (g₀ s)) ~[atTop] g₀) ∧
      ((fun s : ℝ ↦ max (5 * s) (g₀ s)) =O[atTop] g₀) ∧
      ∃ s₀ : ℝ, 0 < s₀ ∧ S.growthBound < (s₀ : EReal) ∧
        {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet ∧
        ∀ z : ℂ, 0 < z.re → z.re < s₀ →
          ‖(S.complexGenerator hS).resolvent z‖ ≤ g₀ (1 / z.re) := by
  obtain ⟨hnot_fin, S, hS, hstd5, _, _, _, hgt1, _⟩ :=
    infiniteDim_nonContractive_standardKreiss_witness
  have h5 := hstd5.hasGeneralizedKreissBound
  have hgb : S.growthBound ≤ 0 := growthBound_le_zero_of_hasGeneralizedKreissBound S hS h5
  have hK_max : HasGeneralizedKreissBound (S.complexGenerator hS)
      (fun s : ℝ ↦ max (5 * s) (g₀ s)) :=
    ⟨fun s hs ↦ (by positivity : 0 < 5 * s).trans_le (le_max_left _ _),
      fun _ ha _ hb hab ↦ max_le_max (mul_le_mul_of_nonneg_left hab (by norm_num))
        (hg₀_mono ha hb hab),
      h5.rightHalfPlane_subset_resolventSet,
      fun _ hz ↦ (h5.norm_resolvent_le hz).trans (le_max_left _ _)⟩
  have hev : (fun s : ℝ ↦ max (5 * s) (g₀ s)) =ᶠ[atTop] g₀ := by
    filter_upwards [eventually_ge_atTop T₀] with t ht using max_eq_right (hT₀ t ht)
  have hs₀_pos : 0 < T₀⁻¹ := inv_pos.mpr hT₀_pos
  have hs₀_gt : S.growthBound < ((T₀⁻¹ : ℝ) : EReal) :=
    hgb.trans_lt (EReal.coe_zero ▸ EReal.coe_lt_coe_iff.mpr hs₀_pos)
  refine ⟨hnot_fin, S, hS, hgt1, hgb, hK_max, hev, hev.isEquivalent, hev.isBigO,
    T₀⁻¹, hs₀_pos, hs₀_gt, fun _ hz ↦ h5.mem_resolventSet hz.1, fun z hz hlt ↦ ?_⟩
  have h1_ge : T₀ ≤ 1 / z.re := by rw [← inv_inv T₀, one_div]; exact inv_anti₀ hz hlt.le
  exact (h5.norm_resolvent_le hz).trans (hT₀ (1 / z.re) h1_ge)

/-- **Infinite-dimensional non-contractive `powerRate` witness ($\alpha > 1$)**: for every
$\alpha > 1$, the infinite-dimensional complex Hilbert space `Ell2BlockHilbert` carries a
non-contractive complex-linear $C_0$-semigroup `S` (`1 < ‖S.realOperator (1 / 2)‖`,
`S.growthBound ≤ 0`) simultaneously satisfying the global Kreiss bound with
`fun s ↦ max (5 * s) (powerRate α s) =ᶠ[atTop] powerRate α` and the strip resolvent bound
`‖(S.complexGenerator hS).resolvent z‖ ≤ powerRate α (1 / z.re)` on `0 < z.re < s₀`. -/
theorem infiniteDim_nonContractive_powerRate_witness {α : ℝ} (hα : 1 < α) :
    ¬ FiniteDimensional ℂ Ell2BlockHilbert ∧
    ∃ (S : StronglyContinuousSemigroup Ell2BlockHilbert) (hS : S.IsComplexLinear),
      1 < ‖S.realOperator (1 / 2)‖ ∧ S.growthBound ≤ 0 ∧
      HasGeneralizedKreissBound (S.complexGenerator hS)
        (fun s : ℝ ↦ max (5 * s) (powerRate α s)) ∧
      ((fun s : ℝ ↦ max (5 * s) (powerRate α s)) =ᶠ[atTop] powerRate α) ∧
      ((fun s : ℝ ↦ max (5 * s) (powerRate α s)) ~[atTop] powerRate α) ∧
      ((fun s : ℝ ↦ max (5 * s) (powerRate α s)) =O[atTop] powerRate α) ∧
      ∃ s₀ : ℝ, 0 < s₀ ∧ S.growthBound < (s₀ : EReal) ∧
        {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet ∧
        ∀ z : ℂ, 0 < z.re → z.re < s₀ →
          ‖(S.complexGenerator hS).resolvent z‖ ≤ powerRate α (1 / z.re) := by
  have hsub : 0 < α - 1 := sub_pos.mpr hα
  set T₀ : ℝ := (5 : ℝ) ^ (1 / (α - 1))
  have hT₀_pos : 0 < T₀ := Real.rpow_pos_of_pos (by norm_num) _
  refine infiniteDim_nonContractive_profile_witness (powerRate_monotoneOn (by linarith))
    hT₀_pos fun t ht ↦ ?_
  have ht_pos : 0 < t := hT₀_pos.trans_le ht
  have h5_le : 5 ≤ t ^ (α - 1) := by
    calc (5 : ℝ) = T₀ ^ (α - 1) := by
          dsimp [T₀]; rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hsub.ne', Real.rpow_one]
      _ ≤ t ^ (α - 1) := Real.rpow_le_rpow hT₀_pos.le ht hsub.le
  calc 5 * t ≤ t ^ (α - 1) * t := mul_le_mul_of_nonneg_right h5_le ht_pos.le
    _ = powerRate α t :=
      (Real.rpow_add_one ht_pos.ne' (α - 1)).symm.trans (by rw [powerRate_apply]; congr 1; ring)

/-- **Infinite-dimensional non-contractive `logRate` witness ($\beta > 0$)**: for every
$\beta > 0$, the infinite-dimensional complex Hilbert space `Ell2BlockHilbert` carries a
non-contractive complex-linear $C_0$-semigroup `S` (`1 < ‖S.realOperator (1 / 2)‖`,
`S.growthBound ≤ 0`) simultaneously satisfying the global Kreiss bound with
`fun s ↦ max (5 * s) (logRate β s) =ᶠ[atTop] logRate β` and the strip resolvent bound
`‖(S.complexGenerator hS).resolvent z‖ ≤ logRate β (1 / z.re)` on `0 < z.re < s₀`. -/
theorem infiniteDim_nonContractive_logRate_witness {β : ℝ} (hβ : 0 < β) :
    ¬ FiniteDimensional ℂ Ell2BlockHilbert ∧
    ∃ (S : StronglyContinuousSemigroup Ell2BlockHilbert) (hS : S.IsComplexLinear),
      1 < ‖S.realOperator (1 / 2)‖ ∧ S.growthBound ≤ 0 ∧
      HasGeneralizedKreissBound (S.complexGenerator hS)
        (fun s : ℝ ↦ max (5 * s) (logRate β s)) ∧
      ((fun s : ℝ ↦ max (5 * s) (logRate β s)) =ᶠ[atTop] logRate β) ∧
      ((fun s : ℝ ↦ max (5 * s) (logRate β s)) ~[atTop] logRate β) ∧
      ((fun s : ℝ ↦ max (5 * s) (logRate β s)) =O[atTop] logRate β) ∧
      ∃ s₀ : ℝ, 0 < s₀ ∧ S.growthBound < (s₀ : EReal) ∧
        {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet ∧
        ∀ z : ℂ, 0 < z.re → z.re < s₀ →
          ‖(S.complexGenerator hS).resolvent z‖ ≤ logRate β (1 / z.re) := by
  set r : ℝ := (5 : ℝ) ^ (1 / β)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  refine infiniteDim_nonContractive_profile_witness (logRate_monotoneOn hβ.le)
    (Real.exp_pos r) fun t ht ↦ ?_
  have ht_pos : 0 < t := (Real.exp_pos r).trans_le ht
  have hr_le_log : r ≤ Real.log (t + 1) :=
    (Real.log_exp r).symm.trans_le (Real.log_le_log (Real.exp_pos r) (by linarith))
  have h5_le : 5 ≤ (Real.log (t + 1)) ^ β := by
    calc (5 : ℝ) = r ^ β := by
          dsimp [r]; rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hβ.ne', Real.rpow_one]
      _ ≤ (Real.log (t + 1)) ^ β := Real.rpow_le_rpow hr_pos.le hr_le_log hβ.le
  calc 5 * t = t * 5 := mul_comm 5 t
    _ ≤ t * (Real.log (t + 1)) ^ β := mul_le_mul_of_nonneg_left h5_le ht_pos.le
    _ = logRate β t := (logRate_apply β t).symm

/-- **Infinite-dimensional non-contractive `doubleLogRate` witness ($\gamma > 0$)**: for every
$\gamma > 0$, the infinite-dimensional complex Hilbert space `Ell2BlockHilbert` carries a
non-contractive complex-linear $C_0$-semigroup `S` (`1 < ‖S.realOperator (1 / 2)‖`,
`S.growthBound ≤ 0`) simultaneously satisfying the global Kreiss bound with
`fun s ↦ max (5 * s) (doubleLogRate γ s) =ᶠ[atTop] doubleLogRate γ` and the strip resolvent bound
`‖(S.complexGenerator hS).resolvent z‖ ≤ doubleLogRate γ (1 / z.re)` on `0 < z.re < s₀`. -/
theorem infiniteDim_nonContractive_doubleLogRate_witness {γ : ℝ} (hγ : 0 < γ) :
    ¬ FiniteDimensional ℂ Ell2BlockHilbert ∧
    ∃ (S : StronglyContinuousSemigroup Ell2BlockHilbert) (hS : S.IsComplexLinear),
      1 < ‖S.realOperator (1 / 2)‖ ∧ S.growthBound ≤ 0 ∧
      HasGeneralizedKreissBound (S.complexGenerator hS)
        (fun s : ℝ ↦ max (5 * s) (doubleLogRate γ s)) ∧
      ((fun s : ℝ ↦ max (5 * s) (doubleLogRate γ s)) =ᶠ[atTop] doubleLogRate γ) ∧
      ((fun s : ℝ ↦ max (5 * s) (doubleLogRate γ s)) ~[atTop] doubleLogRate γ) ∧
      ((fun s : ℝ ↦ max (5 * s) (doubleLogRate γ s)) =O[atTop] doubleLogRate γ) ∧
      ∃ s₀ : ℝ, 0 < s₀ ∧ S.growthBound < (s₀ : EReal) ∧
        {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet ∧
        ∀ z : ℂ, 0 < z.re → z.re < s₀ →
          ‖(S.complexGenerator hS).resolvent z‖ ≤ doubleLogRate γ (1 / z.re) := by
  refine infiniteDim_nonContractive_profile_witness (doubleLogRate_monotoneOn hγ.le)
    (Real.exp_pos 25) fun t ht ↦ ?_
  have ht_pos : 0 < t := (Real.exp_pos 25).trans_le ht
  have h25_le_log : 25 ≤ Real.log (t + 1) :=
    (Real.log_exp 25).symm.trans_le (Real.log_le_log (Real.exp_pos 25) (by linarith))
  have h5_le_sqrt : 5 ≤ Real.sqrt (Real.log (t + 1)) := by
    have h5_eq : (5 : ℝ) = Real.sqrt 25 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h5_eq.trans_le (Real.sqrt_le_sqrt h25_le_log)
  have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp1_le : Real.exp 1 ≤ 25 := by
    have hsplit : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have he_le_log : Real.exp 1 ≤ Real.log (t + Real.exp 1) :=
    (Real.log_exp (Real.exp 1)).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      (by linarith [Real.exp_le_exp.mpr hexp1_le, Real.exp_pos 1]))
  have hone_le_llog : 1 ≤ Real.log (Real.log (t + Real.exp 1)) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he_le_log)
  have hone_le_rpow : 1 ≤ (Real.log (Real.log (t + Real.exp 1))) ^ γ :=
    Real.one_le_rpow hone_le_llog hγ.le
  calc 5 * t = (t * 5) * 1 := by ring
    _ ≤ (t * Real.sqrt (Real.log (t + 1))) *
          (Real.log (Real.log (t + Real.exp 1))) ^ γ :=
        mul_le_mul (mul_le_mul_of_nonneg_left h5_le_sqrt ht_pos.le) hone_le_rpow
          zero_le_one (by positivity)
    _ = doubleLogRate γ t := (doubleLogRate_apply γ t).symm

end InfiniteDimWitnesses

end Papers.arxiv_2608_16217

end
