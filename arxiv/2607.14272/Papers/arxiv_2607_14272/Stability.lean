module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Xinze Li, Yize Jiang, Luan
   Yang, Minkai Xu, Junhong Liu, "Lyapunov Guidance: A Unified Framework for Stabilizing
   Generative Flows", arXiv:2607.14272 (v1), https://arxiv.org/abs/2607.14272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Analysis.Calculus.Gradient.Basic

import TauCeti.Analysis.Calculus.Gradient

/-!
# Origin and Multi-Attractor Local Exponential Stability (`arXiv:2607.14272v1`)

Formalization of origin Lyapunov exponential stability and multi-attractor local exponential
stability in Section III-B (*Lyapunov Control Theory*) and Section IV-A (*A Unified Lyapunov
Guidance Framework for Flow Matching*) of Jingdong Zhang, Xinze Li, Yize Jiang, Luan Yang, Minkai
Xu, and Junhong Liu, *Lyapunov Guidance: A Unified Framework for Stabilizing Generative Flows*
(`arXiv:2607.14272v1`).

## Main declarations

- **Origin exponential stability**:
  - `hasDerivWithinAt_comp_of_differentiableAt`, `tendsto_zero_of_norm_le_mul_exp`: chain rule for
    the right-hand Lie derivative along trajectories and convergence to zero from exponential norm
    bounds.
  - `exp_stability_origin_of_lyapunov`, `limsup_ereal_log_norm_div_le_of_lyapunov`,
    `limsup_log_norm_div_le_of_lyapunov`: exponential decay of `V (x t)` and `‖x t‖`, convergence
    to `0`, and `EReal` and real-valued Lyapunov exponent bounds `≤ -(δ / p)`.
- **Multi-attractor local exponential stability**:
  - `shiftedLyapunov`, `shiftedLyapunov_def`, `shiftedLyapunov_apply`, `shiftedLyapunov_self`,
    `gradient_shiftedLyapunov`: shifted potential `V_{x^*}(x) = V(x) - V(x^*)`.
  - `IsLocalLyapunovOn`, `isLocalLyapunovOn_def`, `isLocalLyapunovOn_iff`,
    `IsLocalLyapunovOn.mono`: local Lyapunov exponential decrease condition on a neighborhood `U`.
  - `local_exp_stability_of_lyapunov`, `local_exp_stability_of_lyapunov_upper`,
    `local_exp_stability_of_lyapunov_ball`: forward invariance, exponential decay toward `xStar`,
    and convergence for multi-attractor trajectories.

## Source correspondence

- `main.tex` (`arXiv:2607.14272v1`):
  - Section III-B, Theorem 1 (`\label{prop ODE}`, lines 257–261):
    `exp_stability_origin_of_lyapunov`, `limsup_ereal_log_norm_div_le_of_lyapunov`,
    `limsup_log_norm_div_le_of_lyapunov`.
  - Section IV-A, Proposition 1 (`\label{lya cond}`, lines 296–301):
    `shiftedLyapunov`, `IsLocalLyapunovOn`, `local_exp_stability_of_lyapunov`,
    `local_exp_stability_of_lyapunov_upper`, `local_exp_stability_of_lyapunov_ball`.

## Formalization Notes

In Proposition 1 (`\label{lya cond}`, lines 296–301), condition (ii) writes `< -\delta V` rather
than `\le -\delta V_{\vx^\ast}` (which fails when `V(\vx^\ast) > 0`), the conclusion writes
`\|\vx_t - \vx^\ast\| \le \|\vx_0\| \mathrm{e}^{-(\delta/p)t}` (omitting the `\vx^\ast` offset in
`\|\vx_0 - \vx^\ast\|` and the `(C_0 / c_0)^{1/p}` prefactor or sublevel initial factor
`(V_{\vx^\ast}(\vx_0) / c_0)^{1/p}`), and local ball assumptions require the sublevel barrier
`V_{\vx^\ast}(\vx_0) < c_0 \varepsilon^p` for forward invariance of `O(\vx^\ast, \varepsilon)`.
Counterexamples are proved in `Papers.arxiv_2607_14272.Errata` and documented in
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14272

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace Interval

/-! ### 1. Exponential Stability at the Origin -/

section OriginHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma norm_le_rpow_exp_of_lyapunov_le {y : E} {V_y V₀ c p δ τ : ℝ}
    (hc : 0 < c) (hp : 0 < p) (hV₀ : 0 ≤ V₀) (hlow : c * ‖y‖ ^ p ≤ V_y)
    (hdec : V_y ≤ V₀ * Real.exp (-δ * τ)) :
    ‖y‖ ≤ (V₀ / c) ^ (1 / p) * Real.exp (-(δ / p) * τ) := by
  have hpow : ‖y‖ ^ p ≤ (V₀ / c) * Real.exp (-δ * τ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg y) p) hpow
    (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul (norm_nonneg y), mul_one_div_cancel hp.ne', Real.rpow_one,
    Real.mul_rpow (div_nonneg hV₀ hc.le) (Real.exp_pos _).le, ← Real.exp_mul] at hrpow
  exact hrpow.trans_eq (by congr 2; ring)

/-- Exponential norm decay `‖x t‖ ≤ M * exp (-rate * (t - t₀))` (`0 < rate`) implies convergence
of `x` to `0` as `t → ∞`. -/
lemma tendsto_zero_of_norm_le_mul_exp {x : ℝ → E} {M rate t₀ : ℝ} (hrate : 0 < rate)
    (hbound : ∀ t ≥ t₀, ‖x t‖ ≤ M * Real.exp (-rate * (t - t₀))) :
    Tendsto x atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun t ↦ norm_nonneg (x t))
    (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hbound t ht)
  have hlin : Tendsto (fun t : ℝ ↦ -rate * (t - t₀)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hrate)
      (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
  simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul M

private lemma one_div_mul_log_norm_le_of_norm_le {y : E} {M rate t t₀ : ℝ}
    (hy : y ≠ 0) (ht : 0 < t) (hbound : ‖y‖ ≤ M * Real.exp (-rate * (t - t₀))) :
    (1 / t) * Real.log ‖y‖ ≤ (1 / t) * Real.log M - rate * (1 - t₀ / t) := by
  have hM : 0 < M := by
    by_contra hle
    linarith [norm_pos_iff.mpr hy,
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (Real.exp_pos (-rate * (t - t₀))).le]
  have hlog := Real.log_le_log (norm_pos_iff.mpr hy) hbound
  rw [Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  refine (mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr ht.le)).trans_eq ?_
  field_simp [ht.ne']; ring

end OriginHelpers

section OriginStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Right-hand derivative of `V ∘ x` along a trajectory `x` at a point where `V` is
differentiable. -/
lemma hasDerivWithinAt_comp_of_differentiableAt {V : E → ℝ} {x : ℝ → E} {v : E} {t : ℝ}
    (hV : DifferentiableAt ℝ V (x t)) (hx : HasDerivWithinAt x v (Ici t) t) :
    HasDerivWithinAt (fun s ↦ V (x s)) ⟪∇ V (x t), v⟫_ℝ (Ici t) t := by
  have hcomp := hV.hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t hx
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp

private lemma lyapunov_exp_decay_of_differentiableOn {U : Set E} {W : E → ℝ} {f : ℝ → E → E}
    {δ t₀ : ℝ} {x : ℝ → E} (hW : DifferentiableOn ℝ W U) (hW0 : W 0 = 0)
    (hW_pos : ∀ y ∈ U, y ≠ 0 → 0 < W y) (hδ : 0 < δ)
    (hlyap : ∀ t ≥ t₀, ∀ y ∈ U, ⟪∇ W y, f t y⟫_ℝ ≤ -δ * W y)
    (hxU : ∀ t ≥ t₀, x t ∈ U) (hx_cont : ContinuousOn x (Ici t₀))
    (hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt x (f t (x t)) (Ici t) t) :
    ∀ t ≥ t₀, W (x t) ≤ W (x t₀) * Real.exp (-δ * (t - t₀)) := by
  classical
  have hdiff_ne : ∀ y ∈ U, y ≠ 0 → DifferentiableAt ℝ W y := by
    intro y hy hy0
    by_contra hnd
    have hgrad : ∇ W y = 0 := gradient_eq_zero_of_not_differentiableAt hnd
    have h0 : (0 : ℝ) ≤ -δ * W y := by simpa [hgrad] using hlyap t₀ le_rfl y hy
    linarith [mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) (hW_pos y hy hy0)]
  have hW_nn : ∀ y ∈ U, 0 ≤ W y := fun y hy ↦ by
    rcases eq_or_ne y 0 with rfl | hy0
    · exact hW0.ge
    · exact (hW_pos y hy hy0).le
  have hWx_cont : ContinuousOn (fun s ↦ W (x s)) (Ici t₀) :=
    hW.continuousOn.comp hx_cont (fun s hs ↦ hxU s hs)
  have h_no_zero : ∀ a b, t₀ ≤ a → a ≤ b → (∀ s ∈ Icc a b, x s ≠ 0) →
      W (x b) ≤ W (x a) * Real.exp (-δ * (b - a)) := fun a b hta hab hne ↦ by
    simpa only [← neg_mul] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun s ↦ W (x s)) (V' := fun s ↦ ⟪∇ W (x s), f s (x s)⟫_ℝ) (lam := δ)
      (hWx_cont.mono fun _ hs ↦ hta.trans hs.1)
      (fun s hs ↦ hasDerivWithinAt_comp_of_differentiableAt
        (hdiff_ne (x s) (hxU s (hta.trans hs.1)) (hne s (Ico_subset_Icc_self hs)))
        (hx_deriv s (hta.trans hs.1)))
      (fun s hs ↦ hlyap s (hta.trans hs.1) (x s) (hxU s (hta.trans hs.1))) ⟨hab, le_rfl⟩
  intro t ht
  by_cases h_all : ∀ s ∈ Icc t₀ t, x s ≠ 0
  · exact h_no_zero t₀ t le_rfl ht h_all
  · push Not at h_all
    let S : Set ℝ := {s ∈ Icc t₀ t | x s = 0}
    have hS_closed : IsClosed S :=
      (hx_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := h_all
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    let sStar := sSup S
    have hsStar : sStar ∈ S := hS_closed.csSup_mem ⟨s₀, hs₀_mem, hs₀_eq⟩ hS_bdd
    have hWt₀_nn : 0 ≤ W (x t₀) := hW_nn (x t₀) (hxU t₀ le_rfl)
    rcases hsStar.1.2.eq_or_lt with hst | hst
    · have hxt0 : x t = 0 := hst ▸ hsStar.2
      rw [hxt0, hW0]
      exact mul_nonneg hWt₀_nn (Real.exp_pos _).le
    · have hne_after : ∀ r ∈ Ioc sStar t, x r ≠ 0 := fun r hr hrx ↦
        (not_le_of_gt hr.1) (le_csSup hS_bdd ⟨⟨hsStar.1.1.trans hr.1.le, hr.2⟩, hrx⟩)
      have h_eps : ∀ ε ∈ Ioo sStar t, W (x t) ≤ W (x ε) * Real.exp (-δ * (t - ε)) := fun ε hε ↦
        h_no_zero ε t (hsStar.1.1.trans hε.1.le) hε.2.le
          fun r hr ↦ hne_after r ⟨hε.1.trans_le hr.1, hr.2⟩
      have hne_bot : (𝓝[Ioo sStar t] sStar).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT hst]; infer_instance
      have hW_lim : Tendsto (fun ε ↦ W (x ε)) (𝓝[Ioo sStar t] sStar) (𝓝 0) := by
        have hcwa : ContinuousWithinAt (fun ε ↦ W (x ε)) (Icc t₀ t) sStar :=
          (hWx_cont sStar (Icc_subset_Ici_self hsStar.1)).mono Icc_subset_Ici_self
        simpa [hsStar.2, hW0] using hcwa.tendsto.mono_left
          (nhdsWithin_mono sStar fun r (hr : r ∈ Ioo sStar t) ↦
            ⟨hsStar.1.1.trans hr.1.le, hr.2.le⟩)
      have hexp_lim : Tendsto (fun ε ↦ Real.exp (-δ * (t - ε)))
          (𝓝[Ioo sStar t] sStar) (𝓝 (Real.exp (-δ * (t - sStar)))) :=
        (by fun_prop : Continuous fun ε : ℝ ↦
          Real.exp (-δ * (t - ε))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact (ge_of_tendsto (by simpa using hW_lim.mul hexp_lim)
        (eventually_nhdsWithin_of_forall h_eps)).trans (mul_nonneg hWt₀_nn (Real.exp_pos _).le)

private lemma tendsto_lyapunovExponent_bound (M rate t₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 / t) * Real.log M - rate * (1 - t₀ / t)) atTop (𝓝 (-rate)) := by
  have h1 : Tendsto (fun t : ℝ ↦ (1 / t) * Real.log M) atTop (𝓝 (0 * Real.log M)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).mul_const (Real.log M)
  have h2 : Tendsto (fun t : ℝ ↦ rate * (1 - t₀ / t)) atTop (𝓝 (rate * (1 - 0))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).const_mul rate
  simpa using h1.sub h2

/-- **Exponential stability at the origin**: if `V : E → ℝ` is differentiable on `U ⊆ E` with
`V 0 = 0`, `c * ‖y‖ ^ p ≤ V y` on `U` (`0 < c`, `0 < p`), and `⟪∇ V y, f t y⟫_ℝ ≤ -δ * V y` on `U`
(`0 < δ`), then any continuous right-trajectory `x : ℝ → E` in `U` on `[t₀, ∞)` solving
`HasDerivWithinAt x (f t (x t)) (Ici t) t` exhibits exponential decay of `V (x t)` and `‖x t‖`,
converges to `0`, and satisfies the unconditional `EReal` Lyapunov exponent bound
`Filter.limsup ... ≤ -(δ / p)`. -/
theorem exp_stability_origin_of_lyapunov {U : Set E} {V : E → ℝ} {f : ℝ → E → E}
    {c p δ t₀ : ℝ} {x : ℝ → E} (hV : DifferentiableOn ℝ V U) (hV0 : V 0 = 0)
    (hc : 0 < c) (hp : 0 < p) (hlow : ∀ y ∈ U, c * ‖y‖ ^ p ≤ V y) (hδ : 0 < δ)
    (hlyap : ∀ t ≥ t₀, ∀ y ∈ U, ⟪∇ V y, f t y⟫_ℝ ≤ -δ * V y)
    (hxU : ∀ t ≥ t₀, x t ∈ U) (hx_cont : ContinuousOn x (Ici t₀))
    (hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt x (f t (x t)) (Ici t) t) :
    (∀ t ≥ t₀, V (x t) ≤ V (x t₀) * Real.exp (-δ * (t - t₀))) ∧
      (∀ t ≥ t₀, ‖x t‖ ≤ (V (x t₀) / c) ^ (1 / p) * Real.exp (-(δ / p) * (t - t₀))) ∧
      Tendsto x atTop (𝓝 0) ∧
      Filter.limsup (fun t ↦
        let _ := Classical.propDecidable (x t = 0)
        if x t = 0 then (⊥ : EReal) else (((1 / t) * Real.log ‖x t‖ : ℝ) : EReal)) atTop ≤
        (-(δ / p) : ℝ) := by
  classical
  have hW_pos : ∀ y ∈ U, y ≠ 0 → 0 < V y := fun y hy hy0 ↦
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy0) p)) (hlow y hy)
  have hV_dec := lyapunov_exp_decay_of_differentiableOn hV hV0 hW_pos hδ hlyap hxU hx_cont hx_deriv
  have hVt₀_nn : 0 ≤ V (x t₀) :=
    (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) p)).trans (hlow (x t₀) (hxU t₀ le_rfl))
  have hnorm_dec : ∀ t ≥ t₀,
      ‖x t‖ ≤ (V (x t₀) / c) ^ (1 / p) * Real.exp (-(δ / p) * (t - t₀)) := fun t ht ↦
    norm_le_rpow_exp_of_lyapunov_le hc hp hVt₀_nn (hlow (x t) (hxU t ht)) (hV_dec t ht)
  refine ⟨hV_dec, hnorm_dec, tendsto_zero_of_norm_le_mul_exp (div_pos hδ hp) hnorm_dec, ?_⟩
  let M : ℝ := (V (x t₀) / c) ^ (1 / p)
  have hg_lim : Tendsto
      (fun t : ℝ ↦ (((1 / t) * Real.log M - (δ / p) * (1 - t₀ / t) : ℝ) : EReal))
      atTop (𝓝 ((-(δ / p) : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (tendsto_lyapunovExponent_bound M (δ / p) t₀)
  have hev : ∀ᶠ t in atTop, (let _ := Classical.propDecidable (x t = 0)
      if x t = 0 then (⊥ : EReal) else (((1 / t) * Real.log ‖x t‖ : ℝ) : EReal)) ≤
      (((1 / t) * Real.log M - (δ / p) * (1 - t₀ / t) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop (max t₀ 1)] with t ht
    by_cases hxt : x t = 0
    · simp [hxt]
    · simp only [hxt, ↓reduceIte, EReal.coe_le_coe_iff]
      exact one_div_mul_log_norm_le_of_norm_le hxt
        (lt_of_lt_of_le zero_lt_one ((le_max_right t₀ 1).trans ht))
        (hnorm_dec t ((le_max_left t₀ 1).trans ht))
  exact (Filter.limsup_le_limsup hev).trans_eq hg_lim.limsup_eq

/-- Unconditional `EReal` Lyapunov exponent bound when `x t ≠ 0` eventually, avoiding
`IsCoboundedUnder` requirements in `ℝ` when `‖x t‖` decays super-exponentially. -/
theorem limsup_ereal_log_norm_div_le_of_lyapunov {U : Set E} {V : E → ℝ} {f : ℝ → E → E}
    {c p δ t₀ : ℝ} {x : ℝ → E} (hV : DifferentiableOn ℝ V U) (hV0 : V 0 = 0)
    (hc : 0 < c) (hp : 0 < p) (hlow : ∀ y ∈ U, c * ‖y‖ ^ p ≤ V y) (hδ : 0 < δ)
    (hlyap : ∀ t ≥ t₀, ∀ y ∈ U, ⟪∇ V y, f t y⟫_ℝ ≤ -δ * V y)
    (hxU : ∀ t ≥ t₀, x t ∈ U) (hx_cont : ContinuousOn x (Ici t₀))
    (hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt x (f t (x t)) (Ici t) t)
    (hne : ∀ᶠ t in atTop, x t ≠ 0) :
    Filter.limsup (fun t ↦ (((1 / t) * Real.log ‖x t‖ : ℝ) : EReal)) atTop ≤
      (-(δ / p) : ℝ) := by
  have h4 :=
    (exp_stability_origin_of_lyapunov hV hV0 hc hp hlow hδ hlyap hxU hx_cont hx_deriv).2.2.2
  exact (Filter.limsup_congr (hne.mono fun t ht ↦ by simp [ht])).trans_le h4

/-- Real-valued Lyapunov exponent bound `Filter.limsup (fun t ↦ (1 / t) * Real.log ‖x t‖) atTop
≤ -(δ / p)` when `x t ≠ 0` eventually (guarding `Real.log 0 = 0`) and `(1 / t) * Real.log ‖x t‖`
is cobounded below (so the real `limsup` does not collapse to `sInf univ = 0`). -/
theorem limsup_log_norm_div_le_of_lyapunov {U : Set E} {V : E → ℝ} {f : ℝ → E → E}
    {c p δ t₀ : ℝ} {x : ℝ → E} (hV : DifferentiableOn ℝ V U) (hV0 : V 0 = 0)
    (hc : 0 < c) (hp : 0 < p) (hlow : ∀ y ∈ U, c * ‖y‖ ^ p ≤ V y) (hδ : 0 < δ)
    (hlyap : ∀ t ≥ t₀, ∀ y ∈ U, ⟪∇ V y, f t y⟫_ℝ ≤ -δ * V y)
    (hxU : ∀ t ≥ t₀, x t ∈ U) (hx_cont : ContinuousOn x (Ici t₀))
    (hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt x (f t (x t)) (Ici t) t)
    (hne : ∀ᶠ t in atTop, x t ≠ 0)
    (hcobdd : atTop.IsCoboundedUnder (· ≤ ·) (fun t ↦ (1 / t) * Real.log ‖x t‖)) :
    Filter.limsup (fun t ↦ (1 / t) * Real.log ‖x t‖) atTop ≤ -(δ / p) := by
  have hnorm :=
    (exp_stability_origin_of_lyapunov hV hV0 hc hp hlow hδ hlyap hxU hx_cont hx_deriv).2.1
  let M : ℝ := (V (x t₀) / c) ^ (1 / p)
  have hg_lim := tendsto_lyapunovExponent_bound M (δ / p) t₀
  have hev : ∀ᶠ t in atTop, (1 / t) * Real.log ‖x t‖ ≤
      (1 / t) * Real.log M - (δ / p) * (1 - t₀ / t) := by
    filter_upwards [hne, eventually_ge_atTop (max t₀ 1)] with t hxt ht
    exact one_div_mul_log_norm_le_of_norm_le hxt
      (lt_of_lt_of_le zero_lt_one ((le_max_right t₀ 1).trans ht))
      (hnorm t ((le_max_left t₀ 1).trans ht))
  exact (Filter.limsup_le_limsup hev hcobdd hg_lim.isBoundedUnder_le).trans_eq hg_lim.limsup_eq

end OriginStability

/-! ### 2. Multi-Attractor Local Exponential Stability -/

section ShiftedPotential

/-- Shifted Lyapunov potential `V_{xStar}(x) = V x - V xStar` centered at an attractor `xStar`. -/
@[expose]
def shiftedLyapunov {E : Type*} (V : E → ℝ) (xStar x : E) : ℝ := V x - V xStar

/-- Definitional equation for `shiftedLyapunov`. -/
lemma shiftedLyapunov_def {E : Type*} (V : E → ℝ) (xStar x : E) :
    shiftedLyapunov V xStar x = V x - V xStar := rfl

@[simp, grind =]
theorem shiftedLyapunov_apply {E : Type*} (V : E → ℝ) (xStar x : E) :
    shiftedLyapunov V xStar x = V x - V xStar := rfl

/-- `shiftedLyapunov` vanishes at the center `xStar`. -/
theorem shiftedLyapunov_self {E : Type*} (V : E → ℝ) (xStar : E) :
    shiftedLyapunov V xStar xStar = 0 := sub_self (V xStar)

/-- First exit time from `Metric.ball xStar ε` for a continuous trajectory starting inside. -/
lemma exists_first_exit_ball {E : Type*} [PseudoMetricSpace E] {x : ℝ → E} {xStar : E} {ε : ℝ}
    (hx_cont : ContinuousOn x (Ici 0)) (hx0 : x 0 ∈ Metric.ball xStar ε)
    (hexit : ¬ ∀ t ≥ 0, x t ∈ Metric.ball xStar ε) :
    ∃ tStar > 0, x tStar ∉ Metric.ball xStar ε ∧ ∀ s ∈ Ico 0 tStar, x s ∈ Metric.ball xStar ε := by
  push Not at hexit
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x t ∉ Metric.ball xStar ε}
  have hS_closed : IsClosed S := by
    have heq : S = Ici 0 ∩ (Ici 0 ∩ x ⁻¹' (Metric.ball xStar ε)ᶜ) := by ext t; simp [S]
    rw [heq]
    exact isClosed_Ici.inter (hx_cont.preimage_isClosed_of_isClosed isClosed_Ici
      Metric.isOpen_ball.isClosed_compl)
  obtain ⟨t₁, ht₁_nn, ht₁_out⟩ := hexit
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  let tStar := sInf S
  have htStar : tStar ∈ S := hS_closed.csInf_mem ⟨t₁, ht₁_nn, ht₁_out⟩ hS_bdd
  refine ⟨tStar, lt_of_le_of_ne htStar.1 (fun h ↦ htStar.2 (h ▸ hx0)), htStar.2, fun s hs ↦ ?_⟩
  by_contra hs_out
  exact (not_le_of_gt hs.2) (csInf_le hS_bdd ⟨hs.1, hs_out⟩)

end ShiftedPotential

section LocalStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Shifting a function by a constant does not change its gradient. -/
@[simp]
theorem gradient_shiftedLyapunov (V : E → ℝ) (xStar x : E) :
    ∇ (shiftedLyapunov V xStar) x = ∇ V x := by
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ V y - V xStar) x) =
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V x)
  rw [fderiv_sub_const]

/-- Local Lyapunov exponential decrease condition on a neighborhood `U` of `xStar` with rate `δ`
for the controlled vector field `u + c`. -/
@[expose]
def IsLocalLyapunovOn (u c : ℝ → E → E) (V : E → ℝ) (xStar : E) (U : Set E) (δ : ℝ) : Prop :=
  ∀ t x, x ∈ U → ⟪∇ V x, u t x + c t x⟫_ℝ ≤ -δ * shiftedLyapunov V xStar x

/-- Definitional characterization of `IsLocalLyapunovOn`. -/
lemma isLocalLyapunovOn_def (u c : ℝ → E → E) (V : E → ℝ) (xStar : E) (U : Set E) (δ : ℝ) :
    IsLocalLyapunovOn u c V xStar U δ ↔
      ∀ t x, x ∈ U → ⟪∇ V x, u t x + c t x⟫_ℝ ≤ -δ * shiftedLyapunov V xStar x := Iff.rfl

@[simp, grind =]
theorem isLocalLyapunovOn_iff (u c : ℝ → E → E) (V : E → ℝ) (xStar : E) (U : Set E) (δ : ℝ) :
    IsLocalLyapunovOn u c V xStar U δ ↔
      ∀ t x, x ∈ U → ⟪∇ V x, u t x + c t x⟫_ℝ ≤ -δ * (V x - V xStar) := Iff.rfl

/-- Restricting `IsLocalLyapunovOn` to a smaller neighborhood. -/
theorem IsLocalLyapunovOn.mono {u c : ℝ → E → E} {V : E → ℝ} {xStar : E}
    {U₁ U₂ : Set E} {δ : ℝ} (h : IsLocalLyapunovOn u c V xStar U₂ δ) (hsub : U₁ ⊆ U₂) :
    IsLocalLyapunovOn u c V xStar U₁ δ :=
  fun t x hx ↦ h t x (hsub hx)

/-- Right-hand derivative of `r ↦ shiftedLyapunov V xStar (x r)` inside `Metric.ball xStar ε`. -/
lemma hasDerivWithinAt_shiftedLyapunov_ball {u c : ℝ → E → E} {V : E → ℝ}
    {xStar : E} {ε : ℝ} {x : ℝ → E} {s : ℝ}
    (hV : DifferentiableOn ℝ V (Metric.ball xStar ε))
    (hs_ball : x s ∈ Metric.ball xStar ε)
    (hx_d : HasDerivWithinAt x (u s (x s) + c s (x s)) (Ici s) s) :
    HasDerivWithinAt (fun r ↦ shiftedLyapunov V xStar (x r))
      ⟪∇ V (x s), u s (x s) + c s (x s)⟫_ℝ (Ici s) s := by
  have hVs := hV.differentiableAt (Metric.isOpen_ball.mem_nhds hs_ball)
  simpa [shiftedLyapunov_def] using
    (hasDerivWithinAt_comp_of_differentiableAt hVs hx_d).sub_const (V xStar)

/-- Monotonicity of `shiftedLyapunov V xStar (x s)` before the first exit time `tStar`. -/
lemma shiftedLyapunov_le_initial_before_exit {u c : ℝ → E → E} {V : E → ℝ}
    {xStar : E} {ε tStar : ℝ} {x : ℝ → E}
    (hV : DifferentiableOn ℝ V (Metric.ball xStar ε))
    (hnonpos : ∀ t ≥ 0, ∀ y ∈ Metric.ball xStar ε, ⟪∇ V y, u t y + c t y⟫_ℝ ≤ 0)
    (hbefore : ∀ s ∈ Ico 0 tStar, x s ∈ Metric.ball xStar ε)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (u t (x t) + c t (x t)) (Ici t) t)
    {s : ℝ} (hs : s ∈ Ico 0 tStar) :
    shiftedLyapunov V xStar (x s) ≤ shiftedLyapunov V xStar (x 0) := by
  have hsub : Icc 0 s ⊆ Ico 0 tStar := fun _ hr ↦ ⟨hr.1, hr.2.trans_lt hs.2⟩
  have hcont_s : ContinuousOn (fun r ↦ shiftedLyapunov V xStar (x r)) (Icc 0 s) :=
    (hV.sub_const (V xStar)).continuousOn.comp (hx_cont.mono fun _ hr ↦ hr.1)
      (fun r hr ↦ hbefore r (hsub hr))
  have hderiv_s : ∀ r ∈ Ico 0 s, HasDerivWithinAt (fun q ↦ shiftedLyapunov V xStar (x q))
      ⟪∇ V (x r), u r (x r) + c r (x r)⟫_ℝ (Ici r) r := fun r hr ↦
    hasDerivWithinAt_shiftedLyapunov_ball hV (hbefore r (hsub (Ico_subset_Icc_self hr)))
      (hx_deriv r hr.1)
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hcont_s hderiv_s
    (fun r hr ↦ by simpa using hnonpos r hr.1 (x r) (hbefore r (hsub (Ico_subset_Icc_self hr))))
    ⟨hs.1, le_rfl⟩

/-- Monotonicity of `t ↦ shiftedLyapunov V xStar (x t)` on `[0, ∞)` when `x` stays in
`Metric.ball xStar ε` with nonpositive Lie derivative. -/
lemma antitoneOn_shiftedLyapunov_ball {u c : ℝ → E → E} {V : E → ℝ}
    {xStar : E} {ε : ℝ} {x : ℝ → E}
    (hV : DifferentiableOn ℝ V (Metric.ball xStar ε))
    (hnonpos : ∀ t ≥ 0, ∀ y ∈ Metric.ball xStar ε, ⟪∇ V y, u t y + c t y⟫_ℝ ≤ 0)
    (hball : ∀ t ≥ 0, x t ∈ Metric.ball xStar ε)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (u t (x t) + c t (x t)) (Ici t) t) :
    AntitoneOn (fun t ↦ shiftedLyapunov V xStar (x t)) (Ici 0) := by
  intro s (hs : 0 ≤ s) t (_ht : 0 ≤ t) hst
  have hcont_W : ContinuousOn (fun r ↦ shiftedLyapunov V xStar (x r)) (Ici s) :=
    (hV.sub_const (V xStar)).continuousOn.comp (hx_cont.mono fun _ hr ↦ hs.trans hr)
      (fun r hr ↦ hball r (hs.trans hr))
  have hderiv_W : ∀ r ∈ Ici s, HasDerivWithinAt (fun q ↦ shiftedLyapunov V xStar (x q))
      ⟪∇ V (x r), u r (x r) + c r (x r)⟫_ℝ (Ici r) r := fun r hr ↦
    hasDerivWithinAt_shiftedLyapunov_ball hV (hball r (hs.trans hr)) (hx_deriv r (hs.trans hr))
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hcont_W hderiv_W
    (fun r hr ↦ by simpa using hnonpos r (hs.trans hr) (x r) (hball r (hs.trans hr))) hst

/-- **Multi-attractor local exponential stability**: if `V` is differentiable on
`Metric.ball xStar ε` (`0 < ε`), `c₀ * ‖y - xStar‖ ^ p ≤ shiftedLyapunov V xStar y` (`0 < c₀`,
`0 < p`), `IsLocalLyapunovOn u c V xStar (Metric.ball xStar ε) δ` (`0 < δ`), and the initial point
satisfies `x 0 ∈ Metric.ball xStar ε` and `shiftedLyapunov V xStar (x 0) < c₀ * ε ^ p`, then any
continuous right-trajectory `x` on `[0, ∞)` with `HasDerivWithinAt x (u t (x t) + c t (x t))
(Ici t) t` remains in `Metric.ball xStar ε` for all `t ≥ 0` and satisfies
`‖x t - xStar‖ ≤ (shiftedLyapunov V xStar (x 0) / c₀) ^ (1 / p) * Real.exp (-(δ / p) * t)` and
`Tendsto x atTop (𝓝 xStar)`. -/
theorem local_exp_stability_of_lyapunov {u c : ℝ → E → E} {V : E → ℝ} {xStar : E}
    {ε c₀ p δ : ℝ} {x : ℝ → E} (hε : 0 < ε)
    (hV : DifferentiableOn ℝ V (Metric.ball xStar ε)) (hc₀ : 0 < c₀) (hp : 0 < p)
    (hlow : ∀ y ∈ Metric.ball xStar ε, c₀ * ‖y - xStar‖ ^ p ≤ shiftedLyapunov V xStar y)
    (hδ : 0 < δ) (hlyap : IsLocalLyapunovOn u c V xStar (Metric.ball xStar ε) δ)
    (hx0_ball : x 0 ∈ Metric.ball xStar ε)
    (hx0_sub : shiftedLyapunov V xStar (x 0) < c₀ * ε ^ p)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (u t (x t) + c t (x t)) (Ici t) t) :
    (∀ t ≥ 0, x t ∈ Metric.ball xStar ε) ∧
      (∀ t ≥ 0, ‖x t - xStar‖ ≤
        (shiftedLyapunov V xStar (x 0) / c₀) ^ (1 / p) * Real.exp (-(δ / p) * t)) ∧
      Tendsto x atTop (𝓝 xStar) := by
  let W : E → ℝ := shiftedLyapunov V xStar
  have hnonpos : ∀ t ≥ 0, ∀ y ∈ Metric.ball xStar ε, ⟪∇ V y, u t y + c t y⟫_ℝ ≤ 0 := fun t _ y hy ↦
    (hlyap t y hy).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le)
      ((mul_nonneg hc₀.le (Real.rpow_nonneg (norm_nonneg _) p)).trans (hlow y hy)))
  have hball : ∀ t ≥ 0, x t ∈ Metric.ball xStar ε := by
    by_contra hnot
    obtain ⟨tStar, htStar_pos, htStar_out, hbefore⟩ :=
      exists_first_exit_ball hx_cont hx0_ball hnot
    have hne_bot : (𝓝[Ioo 0 tStar] tStar).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT htStar_pos]; infer_instance
    have hlim : Tendsto (fun T ↦ c₀ * ‖x T - xStar‖ ^ p)
        (𝓝[Ioo 0 tStar] tStar) (𝓝 (c₀ * ‖x tStar - xStar‖ ^ p)) := by
      have h1 : Tendsto x (𝓝[Ioo 0 tStar] tStar) (𝓝 (x tStar)) :=
        (hx_cont tStar (le_of_lt htStar_pos)).tendsto.mono_left
          (nhdsWithin_mono tStar fun r (hr : r ∈ Ioo 0 tStar) ↦ hr.1.le)
      exact ((h1.sub tendsto_const_nhds).norm.rpow_const (Or.inr hp.le)).const_mul c₀
    have hle_lim : c₀ * ‖x tStar - xStar‖ ^ p ≤ W (x 0) :=
      le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun T hT ↦
        (hlow (x T) (hbefore T ⟨hT.1.le, hT.2⟩)).trans
          (shiftedLyapunov_le_initial_before_exit hV hnonpos hbefore hx_cont hx_deriv
            ⟨hT.1.le, hT.2⟩))
    have hpow_lt : ‖x tStar - xStar‖ ^ p < ε ^ p :=
      (mul_lt_mul_iff_right₀ hc₀).mp (hle_lim.trans_lt hx0_sub)
    have hdist_lt : dist (x tStar) xStar < ε := by
      rw [dist_eq_norm]
      have hr := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) p) hpow_lt (one_div_pos.mpr hp)
      rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hε.le,
        mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hr
    exact htStar_out (Metric.mem_ball.mpr hdist_lt)
  let Wtilde : E → ℝ := fun z ↦ W (z + xStar)
  let z : ℝ → E := fun t ↦ x t - xStar
  have hmem_iff : ∀ y : E, y ∈ Metric.ball (0 : E) ε ↔ y + xStar ∈ Metric.ball xStar ε := fun y ↦ by
    simp [Metric.mem_ball, dist_eq_norm]
  have hWtilde_diff : DifferentiableOn ℝ Wtilde (Metric.ball (0 : E) ε) :=
    (hV.sub_const (V xStar)).comp (differentiableOn_id.add_const xStar)
      (fun y hy ↦ (hmem_iff y).mp hy)
  have hWtilde_grad : ∀ y ∈ Metric.ball (0 : E) ε, ∇ Wtilde y = ∇ V (y + xStar) := fun y hy ↦ by
    have hVy := hV.differentiableAt (Metric.isOpen_ball.mem_nhds ((hmem_iff y).mp hy))
    exact ((hVy.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const xStar)).sub_const
      (V xStar)).hasGradientAt.gradient
  have h_orig := exp_stability_origin_of_lyapunov (U := Metric.ball (0 : E) ε)
    (V := Wtilde) (f := fun t z ↦ u t (z + xStar) + c t (z + xStar))
    (c := c₀) (p := p) (δ := δ) (t₀ := 0) (x := z)
    hWtilde_diff (by simp [Wtilde, W]) hc₀ hp
    (fun y hy ↦ by simpa [Wtilde, W] using hlow (y + xStar) ((hmem_iff y).mp hy)) hδ
    (fun t _ y hy ↦ by rw [hWtilde_grad y hy]; exact hlyap t (y + xStar) ((hmem_iff y).mp hy))
    (fun t ht ↦ (hmem_iff (z t)).mpr (by simpa [z] using hball t ht))
    (hx_cont.sub continuousOn_const)
    (fun t ht ↦ by simpa [z] using (hx_deriv t ht).sub_const xStar)
  exact ⟨hball, fun t ht ↦ by simpa [z, Wtilde, W] using h_orig.2.1 t ht,
    by simpa [z] using h_orig.2.2.1.add_const xStar⟩

/-- Upper-bound corollary of `local_exp_stability_of_lyapunov`: when
`shiftedLyapunov V xStar y ≤ C₀ * ‖y - xStar‖ ^ p` on `Metric.ball xStar ε`, the norm decay bound
takes the explicit form
`‖x t - xStar‖ ≤ (C₀ / c₀) ^ (1 / p) * ‖x 0 - xStar‖ * Real.exp (-(δ / p) * t)`. -/
theorem local_exp_stability_of_lyapunov_upper {u c : ℝ → E → E} {V : E → ℝ} {xStar : E}
    {ε c₀ C₀ p δ : ℝ} {x : ℝ → E} (hε : 0 < ε)
    (hV : DifferentiableOn ℝ V (Metric.ball xStar ε))
    (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hp : 0 < p)
    (hlow : ∀ y ∈ Metric.ball xStar ε, c₀ * ‖y - xStar‖ ^ p ≤ shiftedLyapunov V xStar y)
    (hup : ∀ y ∈ Metric.ball xStar ε, shiftedLyapunov V xStar y ≤ C₀ * ‖y - xStar‖ ^ p)
    (hδ : 0 < δ) (hlyap : IsLocalLyapunovOn u c V xStar (Metric.ball xStar ε) δ)
    (hx0_ball : x 0 ∈ Metric.ball xStar ε)
    (hx0_sub : shiftedLyapunov V xStar (x 0) < c₀ * ε ^ p)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (u t (x t) + c t (x t)) (Ici t) t) :
    (∀ t ≥ 0, x t ∈ Metric.ball xStar ε) ∧
      (∀ t ≥ 0, ‖x t - xStar‖ ≤
        (C₀ / c₀) ^ (1 / p) * ‖x 0 - xStar‖ * Real.exp (-(δ / p) * t)) ∧
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨hball, hnorm, htend⟩ := local_exp_stability_of_lyapunov hε hV hc₀ hp hlow hδ hlyap
    hx0_ball hx0_sub hx_cont hx_deriv
  refine ⟨hball, fun t ht ↦ ?_, htend⟩
  have hW0_nn : 0 ≤ shiftedLyapunov V xStar (x 0) :=
    (mul_nonneg hc₀.le (Real.rpow_nonneg (norm_nonneg _) p)).trans (hlow (x 0) hx0_ball)
  have hdiv : shiftedLyapunov V xStar (x 0) / c₀ ≤ (C₀ / c₀) * ‖x 0 - xStar‖ ^ p := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hup (x 0) hx0_ball) hc₀.le
  have hrpow := Real.rpow_le_rpow (div_nonneg hW0_nn hc₀.le) hdiv (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (div_nonneg hC₀ hc₀.le) (Real.rpow_nonneg (norm_nonneg _) p),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow
  exact (hnorm t ht).trans (mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le)

/-- Ball-radius corollary of `local_exp_stability_of_lyapunov_upper`: if
`c₀ * ‖y - xStar‖ ^ p ≤ shiftedLyapunov V xStar y ≤ C₀ * ‖y - xStar‖ ^ p` on
`Metric.ball xStar ε` (`0 < c₀ ≤ C₀`) and `‖x 0 - xStar‖ < (c₀ / C₀) ^ (1 / p) * ε`, then `x 0`
automatically lies in `Metric.ball xStar ε` and inside the sublevel set
`shiftedLyapunov V xStar (x 0) < c₀ * ε ^ p`, yielding forward invariance and exponential decay. -/
theorem local_exp_stability_of_lyapunov_ball {u c : ℝ → E → E} {V : E → ℝ} {xStar : E}
    {ε c₀ C₀ p δ : ℝ} {x : ℝ → E} (hε : 0 < ε)
    (hV : DifferentiableOn ℝ V (Metric.ball xStar ε))
    (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀) (hp : 0 < p)
    (hlow : ∀ y ∈ Metric.ball xStar ε, c₀ * ‖y - xStar‖ ^ p ≤ shiftedLyapunov V xStar y)
    (hup : ∀ y ∈ Metric.ball xStar ε, shiftedLyapunov V xStar y ≤ C₀ * ‖y - xStar‖ ^ p)
    (hδ : 0 < δ) (hlyap : IsLocalLyapunovOn u c V xStar (Metric.ball xStar ε) δ)
    (hx0_rad : ‖x 0 - xStar‖ < (c₀ / C₀) ^ (1 / p) * ε)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (u t (x t) + c t (x t)) (Ici t) t) :
    (∀ t ≥ 0, x t ∈ Metric.ball xStar ε) ∧
      (∀ t ≥ 0, ‖x t - xStar‖ ≤
        (C₀ / c₀) ^ (1 / p) * ‖x 0 - xStar‖ * Real.exp (-(δ / p) * t)) ∧
      Tendsto x atTop (𝓝 xStar) := by
  have hC₀ : 0 < C₀ := hc₀.trans_le hcC
  have hx0_ball : x 0 ∈ Metric.ball xStar ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx0_rad.trans_le (mul_le_of_le_one_left hε.le
      (Real.rpow_le_one (div_nonneg hc₀.le hC₀.le) ((div_le_one hC₀).mpr hcC)
        (one_div_nonneg.mpr hp.le)))
  have hx0_sub : shiftedLyapunov V xStar (x 0) < c₀ * ε ^ p := by
    have hpow_lt := Real.rpow_lt_rpow (norm_nonneg _) hx0_rad hp
    rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hc₀.le hC₀.le) _) hε.le,
      ← Real.rpow_mul (div_nonneg hc₀.le hC₀.le), one_div_mul_cancel hp.ne',
      Real.rpow_one] at hpow_lt
    calc shiftedLyapunov V xStar (x 0) ≤ C₀ * ‖x 0 - xStar‖ ^ p := hup (x 0) hx0_ball
      _ < C₀ * ((c₀ / C₀) * ε ^ p) := mul_lt_mul_of_pos_left hpow_lt hC₀
      _ = c₀ * ε ^ p := by field_simp [hC₀.ne']
  exact local_exp_stability_of_lyapunov_upper hε hV hc₀ hC₀.le hp hlow hup hδ hlyap
    hx0_ball hx0_sub hx_cont hx_deriv

end LocalStability

end Papers.arxiv_2607_14272

end
