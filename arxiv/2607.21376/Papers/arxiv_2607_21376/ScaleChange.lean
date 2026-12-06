module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xianqiang Li and Zhuowei Liu, "Equivalence of Sofic p-Metric Mean Dimensions and a Tame-Metric
Variational Formula", arXiv:2607.21376v1 (2026-07-23), https://arxiv.org/abs/2607.21376v1.
Original paper copyright (c) 2026 Xianqiang Li and Zhuowei Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Logarithmic Scale-Change Lemma for `liminf` and `limsup`

This module formalizes the logarithmic scale-change lemma comparing lower and upper asymptotic
rates normalized by $\log(1 / \varepsilon)$ under a power-law rescaling $r = c t^\alpha$ with
$c > 0$, $\alpha > 0$, and an additive error term $e(t) \to 0$ as $t \to 0^+$.

## Main declarations

- `Papers.arxiv_2607_21376.liminf_div_log_inv_le_of_eventually_le_ennreal`,
  `Papers.arxiv_2607_21376.limsup_div_log_inv_le_of_eventually_le_ennreal`:
  `[0, +∞]`-valued (`ENNReal`) forms of the scale-change inequalities for `liminf` and `limsup`
  along `𝓝[>] 0`.
- `Papers.arxiv_2607_21376.liminf_div_log_inv_le_of_eventually_le`,
  `Papers.arxiv_2607_21376.limsup_div_log_inv_le_of_eventually_le`:
  `EReal` forms for functions nonnegative on `(0, ε₀)` satisfying
  $a(c t^\alpha) \le b(t) + e(t)$ for sufficiently small $t > 0$.
- `Papers.arxiv_2607_21376.liminf_div_log_inv_le_of_eventually_le_const_mul`,
  `Papers.arxiv_2607_21376.limsup_div_log_inv_le_of_eventually_le_const_mul`:
  specializations at $\alpha = 1$ and $e = 0$ for multiplicative rescaling $a(c t) \le b(t)$.

## Source correspondence

Corresponds to `main.tex`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2607_21376

private lemma map_const_mul_rpow_nhdsGT_zero {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Filter.map (fun t : ℝ ↦ c * t ^ α) (𝓝[>] 0) = 𝓝[>] 0 := by
  let φ : ℝ → ℝ := fun t ↦ c * t ^ α
  let ψ : ℝ → ℝ := fun r ↦ (r / c) ^ α⁻¹
  have hφ : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun t ht ↦ ?_⟩
    · have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa [φ] using (ht0.rpow_const_nhds_zero hα).const_mul c
    · exact mul_pos hc (Real.rpow_pos_of_pos ht α)
  have hψ : Tendsto ψ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun r hr ↦ ?_⟩
    · have ht0 : Tendsto (fun r : ℝ ↦ r / c) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).div_const c
      exact ht0.rpow_const_nhds_zero (inv_pos.2 hα)
    · exact Real.rpow_pos_of_pos (div_pos hr hc) α⁻¹
  have hφψ : (φ ∘ ψ) =ᶠ[𝓝[>] 0] id := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    change c * ((r / c) ^ α⁻¹) ^ α = r
    rw [← Real.rpow_mul (div_pos hr hc).le, inv_mul_cancel₀ hα.ne', Real.rpow_one,
      mul_div_cancel₀ _ hc.ne']
  refine le_antisymm hφ ?_
  calc
    𝓝[>] (0 : ℝ) = Filter.map id (𝓝[>] 0) := Filter.map_id.symm
    _ = Filter.map (φ ∘ ψ) (𝓝[>] 0) := Filter.map_congr hφψ.symm
    _ = Filter.map φ (Filter.map ψ (𝓝[>] 0)) := Filter.map_map.symm
    _ ≤ Filter.map φ (𝓝[>] 0) := Filter.map_mono hψ

private lemma tendsto_log_inv_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.log (1 / t)) (𝓝[>] 0) atTop := by
  simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private lemma tendsto_log_inv_div_log_inv_const_mul_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ Real.log (1 / t) / Real.log (1 / (c * t ^ α))) (𝓝[>] 0) (𝓝 α⁻¹) := by
  have h_lim :
      Tendsto (fun t : ℝ ↦ (α - Real.log c / Real.log (1 / t))⁻¹) (𝓝[>] 0) (𝓝 α⁻¹) := by
    have h_zero : Tendsto (fun t : ℝ ↦ Real.log c / Real.log (1 / t)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_inv_nhdsGT_zero
    have h_sub : Tendsto (fun t : ℝ ↦ α - Real.log c / Real.log (1 / t)) (𝓝[>] 0) (𝓝 α) := by
      simpa using tendsto_const_nhds.sub h_zero
    exact h_sub.inv₀ hα.ne'
  refine h_lim.congr' ?_
  have h_clog : Tendsto (fun t : ℝ ↦ Real.log (1 / (c * t ^ α))) (𝓝[>] 0) atTop :=
    tendsto_log_inv_nhdsGT_zero.comp (map_const_mul_rpow_nhdsGT_zero hc hα).le
  filter_upwards [tendsto_log_inv_nhdsGT_zero.eventually_gt_atTop 0,
    h_clog.eventually_gt_atTop 0, self_mem_nhdsWithin] with t htlog hclog ht0
  have htpow : 0 < t ^ α := Real.rpow_pos_of_pos ht0 α
  have hlog_eq : Real.log (1 / (c * t ^ α)) = α * Real.log (1 / t) - Real.log c := by
    rw [one_div, Real.log_inv, Real.log_mul hc.ne' htpow.ne', Real.log_rpow ht0 α,
      one_div, Real.log_inv]
    ring
  rw [hlog_eq]
  have hden : α * Real.log (1 / t) - Real.log c ≠ 0 := by
    rw [← hlog_eq]
    exact hclog.ne'
  have htlog_ne : Real.log (1 / t) ≠ 0 := htlog.ne'
  field_simp

private lemma coe_ennreal_div_of_pos (x : ℝ≥0∞) {y : ℝ} (hy : 0 < y) :
    ((x / ENNReal.ofReal y : ℝ≥0∞) : EReal) = (x : EReal) / (y : EReal) := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, EReal.coe_ennreal_top,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.2 hy) (EReal.coe_ne_top y)]
  · have hdiv : x / ENNReal.ofReal y ≠ ∞ := ENNReal.div_ne_top hx (ENNReal.ofReal_pos.2 hy).ne'
    rw [← EReal.coe_ennreal_toReal hdiv, ENNReal.toReal_div, ENNReal.toReal_ofReal hy.le,
      EReal.coe_div, EReal.coe_ennreal_toReal hx]

private lemma coe_ennreal_liminf (u : ℝ → ℝ≥0∞) :
    ((Filter.liminf u (𝓝[>] 0) : ℝ≥0∞) : EReal) =
      Filter.liminf (fun x ↦ (u x : EReal)) (𝓝[>] 0) :=
  EReal.coe_ennreal_strictMono.monotone.map_liminf_of_continuousAt u
    continuous_coe_ennreal_ereal.continuousAt

private lemma coe_ennreal_limsup (u : ℝ → ℝ≥0∞) :
    ((Filter.limsup u (𝓝[>] 0) : ℝ≥0∞) : EReal) =
      Filter.limsup (fun x ↦ (u x : EReal)) (𝓝[>] 0) :=
  EReal.coe_ennreal_strictMono.monotone.map_limsup_of_continuousAt u
    continuous_coe_ennreal_ereal.continuousAt

private lemma scale_change_pointwise_ennreal {c α : ℝ} {a b : ℝ → ℝ≥0∞} {e : ℝ → ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), a (c * t ^ α) ≤ b t + ENNReal.ofReal (e t)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      a (c * t ^ α) / ENNReal.ofReal (Real.log (1 / (c * t ^ α))) ≤
        ENNReal.ofReal (Real.log (1 / t) / Real.log (1 / (c * t ^ α))) *
          (b t / ENNReal.ofReal (Real.log (1 / t))) +
        ENNReal.ofReal (e t / Real.log (1 / (c * t ^ α))) := by
  have h_clog : Tendsto (fun t : ℝ ↦ Real.log (1 / (c * t ^ α))) (𝓝[>] 0) atTop :=
    tendsto_log_inv_nhdsGT_zero.comp (map_const_mul_rpow_nhdsGT_zero hc hα).le
  filter_upwards [hle, tendsto_log_inv_nhdsGT_zero.eventually_gt_atTop 0,
    h_clog.eventually_gt_atTop 0] with t hle_t htlog hclog
  have ht0 : ENNReal.ofReal (Real.log (1 / t)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 htlog).ne'
  have httop : ENNReal.ofReal (Real.log (1 / t)) ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    a (c * t ^ α) / ENNReal.ofReal (Real.log (1 / (c * t ^ α)))
        ≤ (b t + ENNReal.ofReal (e t)) / ENNReal.ofReal (Real.log (1 / (c * t ^ α))) :=
      ENNReal.div_le_div_right hle_t _
    _ = b t / ENNReal.ofReal (Real.log (1 / (c * t ^ α))) +
          ENNReal.ofReal (e t) / ENNReal.ofReal (Real.log (1 / (c * t ^ α))) :=
      ENNReal.add_div
    _ = (b t / ENNReal.ofReal (Real.log (1 / t))) *
          (ENNReal.ofReal (Real.log (1 / t)) / ENNReal.ofReal (Real.log (1 / (c * t ^ α)))) +
          ENNReal.ofReal (e t) / ENNReal.ofReal (Real.log (1 / (c * t ^ α))) := by
      rw [ENNReal.div_mul_div_cancel ht0 httop]
    _ = ENNReal.ofReal (Real.log (1 / t) / Real.log (1 / (c * t ^ α))) *
          (b t / ENNReal.ofReal (Real.log (1 / t))) +
        ENNReal.ofReal (e t / Real.log (1 / (c * t ^ α))) := by
      simp_rw [ENNReal.ofReal_div_of_pos hclog, mul_comm]

private lemma tendsto_err_div_log_inv_ennreal {c α : ℝ} {e : ℝ → ℝ}
    (hc : 0 < c) (hα : 0 < α) (he : Tendsto e (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ENNReal.ofReal (e t / Real.log (1 / (c * t ^ α)))) (𝓝[>] 0) (𝓝 0) := by
  have h_clog : Tendsto (fun t : ℝ ↦ Real.log (1 / (c * t ^ α))) (𝓝[>] 0) atTop :=
    tendsto_log_inv_nhdsGT_zero.comp (map_const_mul_rpow_nhdsGT_zero hc hα).le
  have h_inv : Tendsto (fun t : ℝ ↦ (Real.log (1 / (c * t ^ α)))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h_clog
  have h_real : Tendsto (fun t : ℝ ↦ e t / Real.log (1 / (c * t ^ α))) (𝓝[>] 0) (𝓝 0) := by
    simpa [div_eq_mul_inv] using he.mul h_inv
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_real

/-- Logarithmic scale-change inequality for `liminf` on `ℝ≥0∞`: if $c, \alpha > 0$,
$e(t) \to 0$ as $t \to 0^+$, and $a(c t^\alpha) \le b(t) + e(t)_+$ for all sufficiently small
$t > 0$, then $\liminf_{r \to 0^+} a(r) / \log(1/r) \le \alpha^{-1} \liminf_{t \to 0^+} b(t) /
\log(1/t)$. -/
theorem liminf_div_log_inv_le_of_eventually_le_ennreal
    {c α : ℝ} {a b : ℝ → ℝ≥0∞} {e : ℝ → ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), a (c * t ^ α) ≤ b t + ENNReal.ofReal (e t)) :
    Filter.liminf (fun r : ℝ ↦ a r / ENNReal.ofReal (Real.log (1 / r))) (𝓝[>] 0) ≤
      ENNReal.ofReal α⁻¹ *
        Filter.liminf (fun t : ℝ ↦ b t / ENNReal.ofReal (Real.log (1 / t))) (𝓝[>] 0) := by
  let u : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.log (1 / t) / Real.log (1 / (c * t ^ α)))
  let v : ℝ → ℝ≥0∞ := fun t ↦ b t / ENNReal.ofReal (Real.log (1 / t))
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (e t / Real.log (1 / (c * t ^ α)))
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝 (ENNReal.ofReal α⁻¹)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_log_inv_div_log_inv_const_mul_rpow hc hα)
  have hu_limsup : Filter.limsup u (𝓝[>] 0) = ENNReal.ofReal α⁻¹ := hu_tend.limsup_eq
  have hu_ne_zero : Filter.limsup u (𝓝[>] 0) ≠ 0 := by
    rw [hu_limsup]
    exact (ENNReal.ofReal_pos.2 (inv_pos.2 hα)).ne'
  have hu_ne_top : Filter.limsup u (𝓝[>] 0) ≠ ∞ := by
    rw [hu_limsup]
    exact ENNReal.ofReal_ne_top
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 0) := tendsto_err_div_log_inv_ennreal hc hα he
  have hpt := scale_change_pointwise_ennreal hc hα hle
  calc
    Filter.liminf (fun r : ℝ ↦ a r / ENNReal.ofReal (Real.log (1 / r))) (𝓝[>] 0)
        = Filter.liminf (fun t : ℝ ↦ a (c * t ^ α) / ENNReal.ofReal (Real.log (1 / (c * t ^ α))))
            (𝓝[>] 0) := by
          nth_rw 1 [← map_const_mul_rpow_nhdsGT_zero hc hα]
          exact (Filter.liminf_comp _ _ _).symm
    _ ≤ Filter.liminf (fun t : ℝ ↦ u t * v t + g t) (𝓝[>] 0) := Filter.liminf_le_liminf hpt
    _ = Filter.liminf (fun t : ℝ ↦ u t * v t) (𝓝[>] 0) :=
      ENNReal.liminf_add_of_right_tendsto_zero hg_tend (fun t ↦ u t * v t)
    _ ≤ Filter.limsup u (𝓝[>] 0) * Filter.liminf v (𝓝[>] 0) :=
      ENNReal.liminf_mul_le (Or.inl hu_ne_zero) (Or.inl hu_ne_top)
    _ = ENNReal.ofReal α⁻¹ * Filter.liminf v (𝓝[>] 0) := by rw [hu_limsup]

/-- Logarithmic scale-change inequality for `limsup` on `ℝ≥0∞`: if $c, \alpha > 0$,
$e(t) \to 0$ as $t \to 0^+$, and $a(c t^\alpha) \le b(t) + e(t)_+$ for all sufficiently small
$t > 0$, then $\limsup_{r \to 0^+} a(r) / \log(1/r) \le \alpha^{-1} \limsup_{t \to 0^+} b(t) /
\log(1/t)$. -/
theorem limsup_div_log_inv_le_of_eventually_le_ennreal
    {c α : ℝ} {a b : ℝ → ℝ≥0∞} {e : ℝ → ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), a (c * t ^ α) ≤ b t + ENNReal.ofReal (e t)) :
    Filter.limsup (fun r : ℝ ↦ a r / ENNReal.ofReal (Real.log (1 / r))) (𝓝[>] 0) ≤
      ENNReal.ofReal α⁻¹ *
        Filter.limsup (fun t : ℝ ↦ b t / ENNReal.ofReal (Real.log (1 / t))) (𝓝[>] 0) := by
  let u : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.log (1 / t) / Real.log (1 / (c * t ^ α)))
  let v : ℝ → ℝ≥0∞ := fun t ↦ b t / ENNReal.ofReal (Real.log (1 / t))
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (e t / Real.log (1 / (c * t ^ α)))
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝 (ENNReal.ofReal α⁻¹)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_log_inv_div_log_inv_const_mul_rpow hc hα)
  have hu_limsup : Filter.limsup u (𝓝[>] 0) = ENNReal.ofReal α⁻¹ := hu_tend.limsup_eq
  have hu_ne_zero : Filter.limsup u (𝓝[>] 0) ≠ 0 := by
    rw [hu_limsup]
    exact (ENNReal.ofReal_pos.2 (inv_pos.2 hα)).ne'
  have hu_ne_top : Filter.limsup u (𝓝[>] 0) ≠ ∞ := by
    rw [hu_limsup]
    exact ENNReal.ofReal_ne_top
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 0) := tendsto_err_div_log_inv_ennreal hc hα he
  have hpt := scale_change_pointwise_ennreal hc hα hle
  calc
    Filter.limsup (fun r : ℝ ↦ a r / ENNReal.ofReal (Real.log (1 / r))) (𝓝[>] 0)
        = Filter.limsup (fun t : ℝ ↦ a (c * t ^ α) / ENNReal.ofReal (Real.log (1 / (c * t ^ α))))
            (𝓝[>] 0) := by
          nth_rw 1 [← map_const_mul_rpow_nhdsGT_zero hc hα]
          exact (Filter.limsup_comp _ _ _).symm
    _ ≤ Filter.limsup (fun t : ℝ ↦ u t * v t + g t) (𝓝[>] 0) := Filter.limsup_le_limsup hpt
    _ = Filter.limsup (fun t : ℝ ↦ u t * v t) (𝓝[>] 0) :=
      ENNReal.limsup_add_of_right_tendsto_zero hg_tend (fun t ↦ u t * v t)
    _ ≤ Filter.limsup u (𝓝[>] 0) * Filter.limsup v (𝓝[>] 0) :=
      ENNReal.limsup_mul_le' (Or.inl hu_ne_zero) (Or.inl hu_ne_top)
    _ = ENNReal.ofReal α⁻¹ * Filter.limsup v (𝓝[>] 0) := by rw [hu_limsup]

private lemma toENNReal_eventually_le {ε₀ c α : ℝ} {a b : ℝ → EReal} {e : ℝ → ℝ}
    (hε₀ : 0 < ε₀) (hb : ∀ t ∈ Set.Ioo 0 ε₀, 0 ≤ b t)
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), a (c * t ^ α) ≤ b t + (e t : EReal)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (a (c * t ^ α)).toENNReal ≤ (b t).toENNReal + ENNReal.ofReal (e t) := by
  filter_upwards [hle, Ioo_mem_nhdsGT hε₀] with t hle_t ht
  have h1 : a (c * t ^ α) ≤ b t + ((ENNReal.ofReal (e t) : ℝ≥0∞) : EReal) := by
    refine hle_t.trans (add_le_add_right ?_ _)
    rw [EReal.coe_ennreal_ofReal]
    exact EReal.coe_le_coe (le_max_left (e t) 0)
  have h2 : a (c * t ^ α) ≤ (((b t).toENNReal + ENNReal.ofReal (e t) : ℝ≥0∞) : EReal) := by
    simpa only [EReal.coe_ennreal_add, EReal.coe_toENNReal (hb t ht)] using h1
  simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal h2

private lemma eventually_coe_ennreal_div_log_inv {ε₀ : ℝ} {f : ℝ → EReal}
    (hε₀ : 0 < ε₀) (hf : ∀ r ∈ Set.Ioo 0 ε₀, 0 ≤ f r) :
    (fun r : ℝ ↦ (((f r).toENNReal / ENNReal.ofReal (Real.log (1 / r)) : ℝ≥0∞) : EReal))
      =ᶠ[𝓝[>] 0] (fun r : ℝ ↦ f r / (Real.log (1 / r) : EReal)) := by
  filter_upwards [Ioo_mem_nhdsGT hε₀,
    tendsto_log_inv_nhdsGT_zero.eventually_gt_atTop 0] with r hr hlog
  rw [coe_ennreal_div_of_pos _ hlog, EReal.coe_toENNReal (hf r hr)]

/-- Logarithmic scale-change inequality for `liminf` on `EReal`: if $\varepsilon_0, c, \alpha > 0$,
$a, b$ are nonnegative on $(0, \varepsilon_0)$, $e(t) \to 0$ as $t \to 0^+$, and
$a(c t^\alpha) \le b(t) + e(t)$ for all sufficiently small $t > 0$, then
$\liminf_{r \to 0^+} a(r) / \log(1/r) \le \alpha^{-1} \liminf_{t \to 0^+} b(t) / \log(1/t)$. -/
theorem liminf_div_log_inv_le_of_eventually_le
    {ε₀ c α : ℝ} {a b : ℝ → EReal} {e : ℝ → ℝ}
    (hε₀ : 0 < ε₀) (hc : 0 < c) (hα : 0 < α)
    (ha : ∀ r ∈ Set.Ioo 0 ε₀, 0 ≤ a r)
    (hb : ∀ t ∈ Set.Ioo 0 ε₀, 0 ≤ b t)
    (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), a (c * t ^ α) ≤ b t + (e t : EReal)) :
    Filter.liminf (fun r : ℝ ↦ a r / (Real.log (1 / r) : EReal)) (𝓝[>] 0) ≤
      ((α⁻¹ : ℝ) : EReal) *
        Filter.liminf (fun t : ℝ ↦ b t / (Real.log (1 / t) : EReal)) (𝓝[>] 0) := by
  have henn := liminf_div_log_inv_le_of_eventually_le_ennreal
    (a := fun r ↦ (a r).toENNReal) (b := fun t ↦ (b t).toENNReal) hc hα he
    (toENNReal_eventually_le hε₀ hb hle)
  have hcast := EReal.coe_ennreal_le_coe_ennreal_iff.2 henn
  rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left (inv_pos.2 hα).le,
    coe_ennreal_liminf, coe_ennreal_liminf] at hcast
  rwa [Filter.liminf_congr (eventually_coe_ennreal_div_log_inv hε₀ ha),
    Filter.liminf_congr (eventually_coe_ennreal_div_log_inv hε₀ hb)] at hcast

/-- Logarithmic scale-change inequality for `limsup` on `EReal`: if $\varepsilon_0, c, \alpha > 0$,
$a, b$ are nonnegative on $(0, \varepsilon_0)$, $e(t) \to 0$ as $t \to 0^+$, and
$a(c t^\alpha) \le b(t) + e(t)$ for all sufficiently small $t > 0$, then
$\limsup_{r \to 0^+} a(r) / \log(1/r) \le \alpha^{-1} \limsup_{t \to 0^+} b(t) / \log(1/t)$. -/
theorem limsup_div_log_inv_le_of_eventually_le
    {ε₀ c α : ℝ} {a b : ℝ → EReal} {e : ℝ → ℝ}
    (hε₀ : 0 < ε₀) (hc : 0 < c) (hα : 0 < α)
    (ha : ∀ r ∈ Set.Ioo 0 ε₀, 0 ≤ a r)
    (hb : ∀ t ∈ Set.Ioo 0 ε₀, 0 ≤ b t)
    (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), a (c * t ^ α) ≤ b t + (e t : EReal)) :
    Filter.limsup (fun r : ℝ ↦ a r / (Real.log (1 / r) : EReal)) (𝓝[>] 0) ≤
      ((α⁻¹ : ℝ) : EReal) *
        Filter.limsup (fun t : ℝ ↦ b t / (Real.log (1 / t) : EReal)) (𝓝[>] 0) := by
  have henn := limsup_div_log_inv_le_of_eventually_le_ennreal
    (a := fun r ↦ (a r).toENNReal) (b := fun t ↦ (b t).toENNReal) hc hα he
    (toENNReal_eventually_le hε₀ hb hle)
  have hcast := EReal.coe_ennreal_le_coe_ennreal_iff.2 henn
  rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left (inv_pos.2 hα).le,
    coe_ennreal_limsup, coe_ennreal_limsup] at hcast
  rwa [Filter.limsup_congr (eventually_coe_ennreal_div_log_inv hε₀ ha),
    Filter.limsup_congr (eventually_coe_ennreal_div_log_inv hε₀ hb)] at hcast

/-- Multiplicative rescaling specialization ($\alpha = 1$, $e = 0$) of the `liminf` logarithmic
scale-change inequality: if $\varepsilon_0, c > 0$, $a, b$ are nonnegative on $(0, \varepsilon_0)$,
and $a(c t) \le b(t)$ for all sufficiently small $t > 0$, then
$\liminf_{r \to 0^+} a(r) / \log(1/r) \le \liminf_{t \to 0^+} b(t) / \log(1/t)$. -/
theorem liminf_div_log_inv_le_of_eventually_le_const_mul
    {ε₀ c : ℝ} {a b : ℝ → EReal}
    (hε₀ : 0 < ε₀) (hc : 0 < c)
    (ha : ∀ r ∈ Set.Ioo 0 ε₀, 0 ≤ a r)
    (hb : ∀ t ∈ Set.Ioo 0 ε₀, 0 ≤ b t)
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), a (c * t) ≤ b t) :
    Filter.liminf (fun r : ℝ ↦ a r / (Real.log (1 / r) : EReal)) (𝓝[>] 0) ≤
      Filter.liminf (fun t : ℝ ↦ b t / (Real.log (1 / t) : EReal)) (𝓝[>] 0) := by
  have hle' : ∀ᶠ t in 𝓝[>] (0 : ℝ), a (c * t ^ (1 : ℝ)) ≤ b t + ((0 : ℝ) : EReal) := by
    simpa only [Real.rpow_one, EReal.coe_zero, add_zero] using hle
  simpa only [inv_one, EReal.coe_one, one_mul] using
    liminf_div_log_inv_le_of_eventually_le hε₀ hc one_pos ha hb tendsto_const_nhds hle'

/-- Multiplicative rescaling specialization ($\alpha = 1$, $e = 0$) of the `limsup` logarithmic
scale-change inequality: if $\varepsilon_0, c > 0$, $a, b$ are nonnegative on $(0, \varepsilon_0)$,
and $a(c t) \le b(t)$ for all sufficiently small $t > 0$, then
$\limsup_{r \to 0^+} a(r) / \log(1/r) \le \limsup_{t \to 0^+} b(t) / \log(1/t)$. -/
theorem limsup_div_log_inv_le_of_eventually_le_const_mul
    {ε₀ c : ℝ} {a b : ℝ → EReal}
    (hε₀ : 0 < ε₀) (hc : 0 < c)
    (ha : ∀ r ∈ Set.Ioo 0 ε₀, 0 ≤ a r)
    (hb : ∀ t ∈ Set.Ioo 0 ε₀, 0 ≤ b t)
    (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), a (c * t) ≤ b t) :
    Filter.limsup (fun r : ℝ ↦ a r / (Real.log (1 / r) : EReal)) (𝓝[>] 0) ≤
      Filter.limsup (fun t : ℝ ↦ b t / (Real.log (1 / t) : EReal)) (𝓝[>] 0) := by
  have hle' : ∀ᶠ t in 𝓝[>] (0 : ℝ), a (c * t ^ (1 : ℝ)) ≤ b t + ((0 : ℝ) : EReal) := by
    simpa only [Real.rpow_one, EReal.coe_zero, add_zero] using hle
  simpa only [inv_one, EReal.coe_one, one_mul] using
    limsup_div_log_inv_le_of_eventually_le hε₀ hc one_pos ha hb tendsto_const_nhds hle'

end Papers.arxiv_2607_21376
