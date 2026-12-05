module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abreu, Geng Chen, Faris El-Katri,
   Erivaldo Lima, "Complex Dynamics of Wave-Character Transitions in Radially Symmetric
   Isentropic Euler Flows: Theory and Numerics", arXiv:2603.09929 (v1),
   https://arxiv.org/abs/2603.09929. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09929.TransportEquations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Characteristic Geometry, Domain of Influence, and Riccati Sign-Invariance Engine

Develops the geometric properties of characteristic flows (`ξ`, `ψ`) and domains of influence
`D(Ω, T)` for Section 3 of Abreu, Chen, El-Katri, and Lima (`arXiv:2603.09929v1`):

1. Strict monotonicity of `C¹` characteristic flows in the initial coordinate `r₀`, proved via
   local Lipschitz continuity and `TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg`.
2. Characteristic ordering `ξ(r₀, t) ≤ ψ(r₀, t)` (strict for `t > 0`) whenever `c₁ < c₂`, and
   endpoint ordering `r₁ ≤ r₂` whenever `ψ(r₁, t) = ξ(r₂, t)`.
3. Characterization of the domain of influence (Remark 3.1):
   `D([a, b], T) = {(r, t) ∈ ℝ × [0, T] | ψ(a, t) ≤ r ≤ ξ(b, t)}`, its compactness, and its
   backward invariance along both `ξ` and `ψ` characteristics.
4. Local sign-crossing lemmas connecting the sign of `g'(t*)` at a zero `g(t*) = 0` to
   `ChangesCToR` and `ChangesRToC`.
5. Unified compact-domain Riccati sign-invariance bootstrap theorem powered by
   `TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg`, establishing both sign-invariant
   domains in outward supersonic (Case 1) and inward supersonic (Case 3) flows.

## Main declarations

* `strictMonoOn_charFlow`, `monotoneOn_charFlow`: spatial monotonicity of `C¹` flows.
* `charFlow_le_of_speed_lt`, `charFlow_lt_of_speed_lt`, `init_le_of_charFlow_eq`: characteristic
  ordering from strict hyperbolicity `c₁ < c₂`.
* `domainOfInfluence_Icc_eq`, `isCompact_domainOfInfluence_Icc`,
  `backward_mem_domainOfInfluence_psi`, `backward_mem_domainOfInfluence_xi`: Remark 3.1,
  compactness, and backward characteristic invariance of `D([a, b], T)`.
* `changesCToR_of_hasDerivAt_pos`, `changesRToC_of_hasDerivAt_neg`: local crossing direction
  from nonzero derivative at a zero.
* `coupled_riccati_sign_invariance`: unified compact-domain bootstrap for coupled Riccati sign
  invariance on `D([a, b], T)`.

## Source correspondence

Source: `msVersion02Mar26.tex` (`arXiv:2603.09929v1`).
- Remark 3.1 (lines 298–303): `domainOfInfluence_Icc_eq`.
- Section 3 local sign-crossing contradiction step (lines 353–396, 547–590, 609–653):
  `changesCToR_of_hasDerivAt_pos`, `changesRToC_of_hasDerivAt_neg`.
- Section 3 Grönwall bootstrap arguments (lines 433–485, 690–741):
  `coupled_riccati_sign_invariance`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_09929

open Set Filter Topology Metric MeasureTheory

/-! ### 1. Local Sign-Crossing and One-Sided Barrier Lemmas -/

section SignCrossing

/-- If `g tStar = 0` and `HasDerivAt g d tStar` with `0 < d`, then `g` transitions strictly from
negative to positive (`ChangesCToR g tStar`) and cannot transition from positive to negative
(`¬ ChangesRToC g tStar`). -/
theorem changesCToR_of_hasDerivAt_pos {g : ℝ → ℝ} {d tStar : ℝ}
    (hg : HasDerivAt g d tStar) (h0 : g tStar = 0) (hd : 0 < d) :
    ChangesCToR g tStar ∧ ¬ ChangesRToC g tStar := by
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (Ioi_mem_nhds hd)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hslope)
  have hct : ChangesCToR g tStar := by
    refine ⟨h0, ε, hε, fun τ hτ ↦ ⟨?_, ?_⟩⟩
    · have hmem : dist (tStar - τ) tStar < ε := by
        rw [Real.dist_eq]
        have : tStar - τ - tStar = -τ := by ring
        rw [this, abs_neg, abs_of_pos hτ.1]
        exact hτ.2
      have hne : tStar - τ ≠ tStar := by linarith [hτ.1]
      have hpos := hball hmem hne
      rw [slope_def_field, h0, sub_zero] at hpos
      have hden : tStar - τ - tStar < 0 := by linarith [hτ.1]
      have hmul := mul_neg_of_pos_of_neg hpos hden
      rwa [div_mul_cancel₀ _ hden.ne] at hmul
    · have hmem : dist (tStar + τ) tStar < ε := by
        rw [Real.dist_eq]
        have : tStar + τ - tStar = τ := by ring
        rw [this, abs_of_pos hτ.1]
        exact hτ.2
      have hne : tStar + τ ≠ tStar := by linarith [hτ.1]
      have hpos := hball hmem hne
      rw [slope_def_field, h0, sub_zero] at hpos
      have hden : 0 < tStar + τ - tStar := by linarith [hτ.1]
      have hmul := mul_pos hpos hden
      rwa [div_mul_cancel₀ _ hden.ne'] at hmul
  exact ⟨hct, not_changesRToC_of_changesCToR hct⟩

/-- If `g tStar = 0` and `HasDerivAt g d tStar` with `d < 0`, then `g` transitions strictly from
positive to negative (`ChangesRToC g tStar`) and cannot transition from negative to positive
(`¬ ChangesCToR g tStar`). -/
theorem changesRToC_of_hasDerivAt_neg {g : ℝ → ℝ} {d tStar : ℝ}
    (hg : HasDerivAt g d tStar) (h0 : g tStar = 0) (hd : d < 0) :
    ChangesRToC g tStar ∧ ¬ ChangesCToR g tStar := by
  have hneg := (changesCToR_of_hasDerivAt_pos hg.neg (by simp [h0]) (neg_pos.mpr hd)).1
  have hrc : ChangesRToC g tStar := by
    obtain ⟨_, ε, hε, h⟩ := hneg
    exact ⟨h0, ε, hε, fun τ hτ ↦ ⟨neg_lt_zero.mp (h τ hτ).1, neg_pos.mp (h τ hτ).2⟩⟩
  exact ⟨hrc, not_changesCToR_of_changesRToC hrc⟩

/-- **Backward barrier lemma**: if `g` is continuous on `[s, t]`, differentiable on `[s, t]` with
`g' τ > 0` whenever `g τ = 0`, and `g t ≤ 0`, then `g τ ≤ 0` for all `τ ∈ [s, t]`. -/
theorem nonpos_on_Icc_of_end_nonpos_of_pos_at_zero {g g' : ℝ → ℝ} {s t : ℝ}
    (hcont : ContinuousOn g (Icc s t))
    (hderiv : ∀ τ ∈ Icc s t, HasDerivAt g (g' τ) τ)
    (hpos : ∀ τ ∈ Icc s t, g τ = 0 → 0 < g' τ)
    (hend : g t ≤ 0) :
    ∀ τ ∈ Icc s t, g τ ≤ 0 := by
  intro τ hτ
  by_contra hgt
  push Not at hgt
  let S : Set ℝ := Icc τ t ∩ g ⁻¹' Iic 0
  have hS_closed : IsClosed S :=
    (hcont.mono (Icc_subset_Icc_left hτ.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨t, right_mem_Icc.mpr hτ.2, hend⟩
  have hS_bdd : BddBelow S := ⟨τ, fun _ hx ↦ hx.1.1⟩
  let τ₀ : ℝ := sInf S
  have hτ₀_mem : τ₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hτ_lt : τ < τ₀ := lt_of_le_of_ne hτ₀_mem.1.1 fun heq ↦ by
    have : g τ ≤ 0 := heq ▸ hτ₀_mem.2
    linarith
  have hgt_left : ∀ x ∈ Ico τ τ₀, 0 < g x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hxS : x ∈ S := ⟨⟨hx.1, hx.2.le.trans hτ₀_mem.1.2⟩, hle⟩
    exact (csInf_le hS_bdd hxS).not_gt hx.2
  have hτ₀_Icc : τ₀ ∈ Icc s t := ⟨hτ.1.trans hτ₀_mem.1.1, hτ₀_mem.1.2⟩
  have hτ₀_zero : g τ₀ = 0 := by
    refine le_antisymm hτ₀_mem.2 ?_
    have htend : Tendsto g (𝓝[<] τ₀) (𝓝 (g τ₀)) :=
      (hderiv τ₀ hτ₀_Icc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsLT hτ_lt] with x hx
      exact (hgt_left x ⟨hx.1.le, hx.2⟩).le)
  have hcross := (changesCToR_of_hasDerivAt_pos (hderiv τ₀ hτ₀_Icc) hτ₀_zero
    (hpos τ₀ hτ₀_Icc hτ₀_zero)).1
  obtain ⟨_, ε, hε, hε_prop⟩ := hcross
  set δ : ℝ := min ε (τ₀ - τ) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hε (sub_pos.mpr hτ_lt))
  have hδ_lt_ε : δ < ε := lt_of_lt_of_le (half_lt_self (lt_min hε (sub_pos.mpr hτ_lt)))
    (min_le_left _ _)
  have hδ_lt_sub : δ < τ₀ - τ := lt_of_lt_of_le (half_lt_self (lt_min hε (sub_pos.mpr hτ_lt)))
    (min_le_right _ _)
  have hneg := (hε_prop δ ⟨hδ_pos, hδ_lt_ε⟩).1
  have hpos' := hgt_left (τ₀ - δ) ⟨by linarith, by linarith⟩
  linarith

/-- **Forward barrier lemma**: if `g` is continuous on `[s, t]`, differentiable on `[s, t]` with
`g' τ > 0` whenever `g τ = 0`, and `0 ≤ g s`, then `0 < g τ` for all `τ ∈ (s, t]`. -/
theorem pos_on_Ioc_of_start_nonneg_of_pos_at_zero {g g' : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hcont : ContinuousOn g (Icc s t))
    (hderiv : ∀ τ ∈ Icc s t, HasDerivAt g (g' τ) τ)
    (hpos : ∀ τ ∈ Icc s t, g τ = 0 → 0 < g' τ)
    (hstart : 0 ≤ g s) :
    ∀ τ ∈ Ioc s t, 0 < g τ := by
  intro τ hτ
  by_contra hle
  push Not at hle
  have hnonpos := nonpos_on_Icc_of_end_nonpos_of_pos_at_zero
    (hcont.mono (Icc_subset_Icc_right hτ.2))
    (fun x hx ↦ hderiv x ⟨hx.1, hx.2.trans hτ.2⟩)
    (fun x hx ↦ hpos x ⟨hx.1, hx.2.trans hτ.2⟩) hle
  have hgs_zero : g s = 0 := le_antisymm (hnonpos s (left_mem_Icc.mpr hτ.1.le)) hstart
  have hcross := (changesCToR_of_hasDerivAt_pos (hderiv s (left_mem_Icc.mpr hst)) hgs_zero
    (hpos s (left_mem_Icc.mpr hst) hgs_zero)).1
  obtain ⟨_, ε, hε, hε_prop⟩ := hcross
  set δ : ℝ := min ε (τ - s) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hε (sub_pos.mpr hτ.1))
  have hδ_lt_ε : δ < ε := lt_of_lt_of_le (half_lt_self (lt_min hε (sub_pos.mpr hτ.1)))
    (min_le_left _ _)
  have hδ_lt_sub : δ < τ - s := lt_of_lt_of_le (half_lt_self (lt_min hε (sub_pos.mpr hτ.1)))
    (min_le_right _ _)
  have hpos' := (hε_prop δ ⟨hδ_pos, hδ_lt_ε⟩).2
  have hle' := hnonpos (s + δ) ⟨by linarith, by linarith⟩
  linarith

end SignCrossing

/-! ### 2. Spatial Monotonicity and Characteristic Ordering -/

section FlowGeometry

/-- **Strict spatial monotonicity of `C¹` characteristic flows**: if `c` is `C¹` on an open set
`U` and `φ` is a characteristic flow for `c` on `Ω × [0, T]` staying in `U`, then `r₀ ↦ φ(r₀, t)`
is strictly increasing on `Ω` for every `t ∈ [0, T]`. -/
theorem strictMonoOn_charFlow {c : ℝ × ℝ → ℝ} {Ω : Set ℝ} {T : ℝ} {U : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → ℝ} (hU : IsOpen U) (hc : ContDiffOn ℝ 1 c U)
    (hφ : IsCharFlow c Ω T U φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    StrictMonoOn (fun r₀ ↦ φ (r₀, t)) Ω := by
  intro r₁ hr₁ r₂ hr₂ hlt
  by_contra hle
  push Not at hle
  let d : ℝ → ℝ := fun s ↦ φ (r₂, s) - φ (r₁, s)
  have hd_cont : ContinuousOn d (Icc 0 t) := by
    have h1 : ContinuousOn (fun s ↦ φ (r₁, s)) (Icc 0 t) :=
      hφ.1.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs ↦ ⟨hr₁, ⟨hs.1, hs.2.trans ht.2⟩⟩)
    have h2 : ContinuousOn (fun s ↦ φ (r₂, s)) (Icc 0 t) :=
      hφ.1.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs ↦ ⟨hr₂, ⟨hs.1, hs.2.trans ht.2⟩⟩)
    exact h2.sub h1
  let S : Set ℝ := Icc 0 t ∩ d ⁻¹' Iic 0
  have hS_closed : IsClosed S :=
    hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨t, right_mem_Icc.mpr ht.1, sub_nonpos.mpr hle⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun heq ↦ by
    have hd0 : d 0 = r₂ - r₁ := by dsimp only [d]; rw [(hφ.2 r₂ hr₂).1, (hφ.2 r₁ hr₁).1]
    have : d 0 ≤ 0 := heq ▸ ht₀_mem.2
    linarith
  have hd_pos_lt : ∀ s ∈ Ico 0 t₀, 0 < d s := by
    intro s hs
    by_contra hnot
    push Not at hnot
    exact (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, hnot⟩).not_gt hs.2
  have ht₀_Icc : t₀ ∈ Icc 0 T := ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht.2⟩
  have hd_t₀_zero : d t₀ = 0 := by
    refine le_antisymm ht₀_mem.2 ?_
    have h1d := (hφ.2 r₁ hr₁).2 t₀ ht₀_Icc
    have h2d := (hφ.2 r₂ hr₂).2 t₀ ht₀_Icc
    have htend : Tendsto d (𝓝[<] t₀) (𝓝 (d t₀)) :=
      (h2d.2.fun_sub h1d.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
      exact (hd_pos_lt s ⟨hs.1.le, hs.2⟩).le)
  have hφ_eq : φ (r₂, t₀) = φ (r₁, t₀) := sub_eq_zero.mp hd_t₀_zero
  set p₀ : ℝ × ℝ := (φ (r₁, t₀), t₀)
  have hp₀_U : p₀ ∈ U := ((hφ.2 r₁ hr₁).2 t₀ ht₀_Icc).1
  obtain ⟨L, V, hV_nhds, hLip⟩ :=
    ((hc.contDiffAt (hU.mem_nhds hp₀_U)).of_le le_rfl).exists_lipschitzOnWith
  have h1_contAt : ContinuousAt (fun s ↦ (φ (r₁, s), s)) t₀ :=
    ((hφ.2 r₁ hr₁).2 t₀ ht₀_Icc).2.continuousAt.prodMk continuousAt_id
  have h2_contAt : ContinuousAt (fun s ↦ (φ (r₂, s), s)) t₀ :=
    ((hφ.2 r₂ hr₂).2 t₀ ht₀_Icc).2.continuousAt.prodMk continuousAt_id
  have h1_ev : ∀ᶠ s in 𝓝 t₀, (φ (r₁, s), s) ∈ V := h1_contAt.tendsto.eventually hV_nhds
  have h2_ev : ∀ᶠ s in 𝓝 t₀, (φ (r₂, s), s) ∈ V := by
    have : (φ (r₂, t₀), t₀) = p₀ := by simp only [p₀, hφ_eq]
    exact (this ▸ h2_contAt.tendsto).eventually hV_nhds
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp (h1_ev.and h2_ev)
  let t₁ : ℝ := max 0 (t₀ - δ / 2)
  have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
  have ht₁_nonneg : 0 ≤ t₁ := le_max_left _ _
  have hsub_V : ∀ s ∈ Icc t₁ t₀, (φ (r₁, s), s) ∈ V ∧ (φ (r₂, s), s) ∈ V := fun s hs ↦ by
    apply hδ_ball
    rw [Real.dist_eq, abs_lt]
    have : t₀ - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
    constructor <;> linarith [hs.2]
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht₁_lt.le
    (f := d) (f' := fun s ↦ c (φ (r₂, s), s) - c (φ (r₁, s), s)) (q := fun _ ↦ (L : ℝ))
    (hd_cont.mono fun s hs ↦ ⟨ht₁_nonneg.trans hs.1, hs.2.trans ht₀_mem.1.2⟩)
    continuousOn_const intervalIntegrable_const
    (fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨ht₁_nonneg.trans hs.1.le, hs.2.le.trans ht₀_Icc.2⟩
      exact ((hφ.2 r₂ hr₂).2 s hsT).2.fun_sub ((hφ.2 r₁ hr₁).2 s hsT).2)
    (fun s hs ↦ by
      have hV := hsub_V s (Ioo_subset_Icc_self hs)
      have hdist := hLip.dist_le_mul (φ (r₂, s), s) hV.2 (φ (r₁, s), s) hV.1
      rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at hdist
      have hd_pos : 0 < d s := hd_pos_lt s ⟨ht₁_nonneg.trans hs.1.le, hs.2⟩
      have habs_d : |φ (r₂, s) - φ (r₁, s)| = d s := abs_of_pos hd_pos
      rw [habs_d] at hdist
      linarith [neg_abs_le (c (φ (r₂, s), s) - c (φ (r₁, s), s))])
  have hd_t₁_pos : 0 < d t₁ := hd_pos_lt t₁ ⟨ht₁_nonneg, ht₁_lt⟩
  have hpos_lhs : 0 < d t₁ * Real.exp (-(∫ _ in t₁..t₀, (L : ℝ))) :=
    mul_pos hd_t₁_pos (Real.exp_pos _)
  linarith

/-- Non-strict spatial monotonicity of `C¹` characteristic flows. -/
theorem monotoneOn_charFlow {c : ℝ × ℝ → ℝ} {Ω : Set ℝ} {T : ℝ} {U : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → ℝ} (hU : IsOpen U) (hc : ContDiffOn ℝ 1 c U)
    (hφ : IsCharFlow c Ω T U φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MonotoneOn (fun r₀ ↦ φ (r₀, t)) Ω :=
  (strictMonoOn_charFlow hU hc hφ ht).monotoneOn

/-- **Characteristic speed ordering**: when `c₁ < c₂` on `U`, any 1-characteristic `ξ(r₀, ·)`
and 2-characteristic `ψ(r₀, ·)` starting at the same `r₀ ∈ Ω` satisfy `ξ(r₀, t) ≤ ψ(r₀, t)` for
all `t ∈ [0, T]` and `ξ(r₀, t) < ψ(r₀, t)` for all `t ∈ (0, T]`. -/
theorem charFlow_lt_of_speed_lt {c₁ c₂ : ℝ × ℝ → ℝ} {Ω : Set ℝ} {T : ℝ} {U : Set (ℝ × ℝ)}
    {ξ ψ : ℝ × ℝ → ℝ} (hspeed : ∀ p ∈ U, c₁ p < c₂ p)
    (hξ : IsCharFlow c₁ Ω T U ξ) (hψ : IsCharFlow c₂ Ω T U ψ)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ω) :
    (∀ t ∈ Icc 0 T, ξ (r₀, t) ≤ ψ (r₀, t)) ∧ (∀ t ∈ Ioc 0 T, ξ (r₀, t) < ψ (r₀, t)) := by
  have hstrict : ∀ t ∈ Ioc 0 T, ξ (r₀, t) < ψ (r₀, t) := fun t ht ↦ by
    have hgt := pos_on_Ioc_of_start_nonneg_of_pos_at_zero ht.1.le
      (g := fun s ↦ ψ (r₀, s) - ξ (r₀, s))
      (g' := fun s ↦ c₂ (ψ (r₀, s), s) - c₁ (ξ (r₀, s), s))
      (fun s hs ↦ (((hψ.2 r₀ hr₀).2 s ⟨hs.1, hs.2.trans ht.2⟩).2.fun_sub
        ((hξ.2 r₀ hr₀).2 s ⟨hs.1, hs.2.trans ht.2⟩).2).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((hψ.2 r₀ hr₀).2 s ⟨hs.1, hs.2.trans ht.2⟩).2.fun_sub
        ((hξ.2 r₀ hr₀).2 s ⟨hs.1, hs.2.trans ht.2⟩).2)
      (fun s hs hzero ↦ by
        have heq : ψ (r₀, s) = ξ (r₀, s) := sub_eq_zero.mp hzero
        rw [heq]
        exact sub_pos.mpr (hspeed _ ((hξ.2 r₀ hr₀).2 s ⟨hs.1, hs.2.trans ht.2⟩).1))
      (by rw [(hψ.2 r₀ hr₀).1, (hξ.2 r₀ hr₀).1, sub_self])
      t (right_mem_Ioc.mpr ht.1)
    linarith
  refine ⟨fun t ht ↦ ?_, hstrict⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [(hξ.2 r₀ hr₀).1, (hψ.2 r₀ hr₀).1]
  · exact (hstrict t ⟨ht_pos, ht.2⟩).le

/-- If `ψ(r₁, t) = ξ(r₂, t)` at some `t ∈ [0, T]` with `c₁ < c₂` on `U`, then `r₁ ≤ r₂`. -/
theorem init_le_of_charFlow_eq {c₁ c₂ : ℝ × ℝ → ℝ} {Ω : Set ℝ} {T : ℝ} {U : Set (ℝ × ℝ)}
    {ξ ψ : ℝ × ℝ → ℝ} (hspeed : ∀ p ∈ U, c₁ p < c₂ p)
    (hξ : IsCharFlow c₁ Ω T U ξ) (hψ : IsCharFlow c₂ Ω T U ψ)
    {r₁ r₂ t : ℝ} (hr₁ : r₁ ∈ Ω) (hr₂ : r₂ ∈ Ω) (ht : t ∈ Icc 0 T)
    (heq : ψ (r₁, t) = ξ (r₂, t)) :
    r₁ ≤ r₂ := by
  have hle := nonpos_on_Icc_of_end_nonpos_of_pos_at_zero
    (g := fun s ↦ ψ (r₁, s) - ξ (r₂, s))
    (g' := fun s ↦ c₂ (ψ (r₁, s), s) - c₁ (ξ (r₂, s), s))
    (fun s hs ↦ (((hψ.2 r₁ hr₁).2 s ⟨hs.1, hs.2.trans ht.2⟩).2.fun_sub
      ((hξ.2 r₂ hr₂).2 s ⟨hs.1, hs.2.trans ht.2⟩).2).continuousAt.continuousWithinAt)
    (fun s hs ↦ ((hψ.2 r₁ hr₁).2 s ⟨hs.1, hs.2.trans ht.2⟩).2.fun_sub
      ((hξ.2 r₂ hr₂).2 s ⟨hs.1, hs.2.trans ht.2⟩).2)
    (fun s hs hzero ↦ by
      have hsame : ψ (r₁, s) = ξ (r₂, s) := sub_eq_zero.mp hzero
      rw [hsame]
      exact sub_pos.mpr (hspeed _ ((hξ.2 r₂ hr₂).2 s ⟨hs.1, hs.2.trans ht.2⟩).1))
    (by linarith) 0 (left_mem_Icc.mpr ht.1)
  rw [(hψ.2 r₁ hr₁).1, (hξ.2 r₂ hr₂).1] at hle
  linarith

end FlowGeometry

/-! ### 3. Remark 3.1, Compactness, and Backward Invariance of `D([a, b], T)` -/

section DomainOfInfluence

/-- Interval characterization of the domain of influence: for a `C¹` strictly hyperbolic flow
(`c₁ < c₂` on open `U`) on `Ω = [a, b]` (`a ≤ b`), `domainOfInfluence ξ ψ (Icc a b) T` equals
`{(r, t) | t ∈ [0, T] ∧ ψ(a, t) ≤ r ≤ ξ(b, t)}`. -/
theorem domainOfInfluence_Icc_eq {c₁ c₂ : ℝ × ℝ → ℝ} {a b T : ℝ} {U : Set (ℝ × ℝ)}
    {ξ ψ : ℝ × ℝ → ℝ} (hab : a ≤ b) (hU : IsOpen U)
    (hc₁ : ContDiffOn ℝ 1 c₁ U) (hc₂ : ContDiffOn ℝ 1 c₂ U)
    (hspeed : ∀ p ∈ U, c₁ p < c₂ p)
    (hξ : IsCharFlow c₁ (Icc a b) T U ξ) (hψ : IsCharFlow c₂ (Icc a b) T U ψ) :
    domainOfInfluence ξ ψ (Icc a b) T =
      {p | p.2 ∈ Icc 0 T ∧ ψ (a, p.2) ≤ p.1 ∧ p.1 ≤ ξ (b, p.2)} := by
  ext ⟨r, t⟩
  simp only [mem_domainOfInfluence_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨ht, r₁, hr₁, r₂, hr₂, hψr, hξr⟩
    have hψ_mono := monotoneOn_charFlow hU hc₂ hψ ht
    have hξ_mono := monotoneOn_charFlow hU hc₁ hξ ht
    refine ⟨ht, ?_, ?_⟩
    · calc ψ (a, t) ≤ ψ (r₁, t) := hψ_mono (left_mem_Icc.mpr hab) hr₁ hr₁.1
        _ = r := hψr
    · calc r = ξ (r₂, t) := hξr.symm
        _ ≤ ξ (b, t) := hξ_mono hr₂ (right_mem_Icc.mpr hab) hr₂.2
  · rintro ⟨ht, hlo, hhi⟩
    have hξa_le_ψa : ξ (a, t) ≤ ψ (a, t) :=
      (charFlow_lt_of_speed_lt hspeed hξ hψ (left_mem_Icc.mpr hab)).1 t ht
    have hξb_le_ψb : ξ (b, t) ≤ ψ (b, t) :=
      (charFlow_lt_of_speed_lt hspeed hξ hψ (right_mem_Icc.mpr hab)).1 t ht
    have hψ_cont : ContinuousOn (fun r₀ ↦ ψ (r₀, t)) (Icc a b) :=
      hψ.1.comp (continuousOn_id.prodMk continuousOn_const) (fun r₀ hr₀ ↦ ⟨hr₀, ht⟩)
    have hξ_cont : ContinuousOn (fun r₀ ↦ ξ (r₀, t)) (Icc a b) :=
      hξ.1.comp (continuousOn_id.prodMk continuousOn_const) (fun r₀ hr₀ ↦ ⟨hr₀, ht⟩)
    obtain ⟨r₁, hr₁, hψr⟩ := intermediate_value_Icc hab hψ_cont ⟨hlo, hhi.trans hξb_le_ψb⟩
    obtain ⟨r₂, hr₂, hξr⟩ := intermediate_value_Icc hab hξ_cont ⟨hξa_le_ψa.trans hlo, hhi⟩
    exact ⟨ht, r₁, hr₁, r₂, hr₂, hψr, hξr⟩

/-- Compactness of `domainOfInfluence ξ ψ (Icc a b) T` for `C¹` strictly hyperbolic flows. -/
theorem isCompact_domainOfInfluence_Icc {c₁ c₂ : ℝ × ℝ → ℝ} {a b T : ℝ} {U : Set (ℝ × ℝ)}
    {ξ ψ : ℝ × ℝ → ℝ} (hab : a ≤ b) (hT : 0 ≤ T) (hU : IsOpen U)
    (hc₁ : ContDiffOn ℝ 1 c₁ U) (hc₂ : ContDiffOn ℝ 1 c₂ U)
    (hspeed : ∀ p ∈ U, c₁ p < c₂ p)
    (hξ : IsCharFlow c₁ (Icc a b) T U ξ) (hψ : IsCharFlow c₂ (Icc a b) T U ψ) :
    IsCompact (domainOfInfluence ξ ψ (Icc a b) T) := by
  rw [domainOfInfluence_Icc_eq hab hU hc₁ hc₂ hspeed hξ hψ]
  have hψa_cont : ContinuousOn (fun t ↦ ψ (a, t)) (Icc 0 T) :=
    hψ.1.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht ↦ ⟨left_mem_Icc.mpr hab, ht⟩)
  have hξb_cont : ContinuousOn (fun t ↦ ξ (b, t)) (Icc 0 T) :=
    hξ.1.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht ↦ ⟨right_mem_Icc.mpr hab, ht⟩)
  have hne : (Icc 0 T).Nonempty := ⟨0, left_mem_Icc.mpr hT⟩
  obtain ⟨tL, _, htL⟩ := isCompact_Icc.exists_isMinOn hne hψa_cont
  obtain ⟨tU, _, htU⟩ := isCompact_Icc.exists_isMaxOn hne hξb_cont
  let B : Set (ℝ × ℝ) := Icc (ψ (a, tL)) (ξ (b, tU)) ×ˢ Icc 0 T
  have hB_compact : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hsub : {p : ℝ × ℝ | p.2 ∈ Icc 0 T ∧ ψ (a, p.2) ≤ p.1 ∧ p.1 ≤ ξ (b, p.2)} ⊆ B := by
    rintro ⟨r, t⟩ ⟨ht, hlo, hhi⟩
    exact ⟨⟨(htL ht).trans hlo, hhi.trans (htU ht)⟩, ht⟩
  have hclosed : IsClosed
      {p : ℝ × ℝ | p.2 ∈ Icc 0 T ∧ ψ (a, p.2) ≤ p.1 ∧ p.1 ≤ ξ (b, p.2)} := by
    have h1 : IsClosed (B ∩ {p : ℝ × ℝ | ψ (a, p.2) ≤ p.1}) := by
      have hc : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 - ψ (a, p.2)) B :=
        continuousOn_fst.sub (hψa_cont.comp continuousOn_snd (fun _ (hp : _ ∈ B) ↦ hp.2))
      simpa only [Set.preimage, mem_Ici, sub_nonneg] using
        hc.preimage_isClosed_of_isClosed hB_compact.isClosed (isClosed_Ici (a := (0 : ℝ)))
    have h2 : IsClosed (B ∩ {p : ℝ × ℝ | p.1 ≤ ξ (b, p.2)}) := by
      have hc : ContinuousOn (fun p : ℝ × ℝ ↦ ξ (b, p.2) - p.1) B :=
        (hξb_cont.comp continuousOn_snd (fun _ (hp : _ ∈ B) ↦ hp.2)).sub continuousOn_fst
      simpa only [Set.preimage, mem_Ici, sub_nonneg] using
        hc.preimage_isClosed_of_isClosed hB_compact.isClosed (isClosed_Ici (a := (0 : ℝ)))
    have heq : {p : ℝ × ℝ | p.2 ∈ Icc 0 T ∧ ψ (a, p.2) ≤ p.1 ∧ p.1 ≤ ξ (b, p.2)} =
        (B ∩ {p : ℝ × ℝ | ψ (a, p.2) ≤ p.1}) ∩ (B ∩ {p : ℝ × ℝ | p.1 ≤ ξ (b, p.2)}) := by
      ext p; constructor
      · intro hp; exact ⟨⟨hsub hp, hp.2.1⟩, ⟨hsub hp, hp.2.2⟩⟩
      · rintro ⟨⟨hpB, hlo⟩, ⟨_, hhi⟩⟩; exact ⟨hpB.2, hlo, hhi⟩
    rw [heq]; exact h1.inter h2
  exact hB_compact.of_isClosed_subset hclosed hsub

/-- **Backward invariance along 2-characteristics `ψ`**: if `(ψ(r₁, t), t) ∈ D([a, b], T)` with
`r₁ ∈ [a, b]`, then `(ψ(r₁, s), s) ∈ D([a, b], T)` for every `s ∈ [0, t]`. -/
theorem backward_mem_domainOfInfluence_psi {c₁ c₂ : ℝ × ℝ → ℝ} {a b T : ℝ} {U : Set (ℝ × ℝ)}
    {ξ ψ : ℝ × ℝ → ℝ} (hab : a ≤ b) (hU : IsOpen U)
    (hc₁ : ContDiffOn ℝ 1 c₁ U) (hc₂ : ContDiffOn ℝ 1 c₂ U)
    (hspeed : ∀ p ∈ U, c₁ p < c₂ p)
    (hξ : IsCharFlow c₁ (Icc a b) T U ξ) (hψ : IsCharFlow c₂ (Icc a b) T U ψ)
    {r₁ t s : ℝ} (hr₁ : r₁ ∈ Icc a b) (ht : (ψ (r₁, t), t) ∈ domainOfInfluence ξ ψ (Icc a b) T)
    (hs : s ∈ Icc 0 t) :
    (ψ (r₁, s), s) ∈ domainOfInfluence ξ ψ (Icc a b) T := by
  rw [domainOfInfluence_Icc_eq hab hU hc₁ hc₂ hspeed hξ hψ] at ht ⊢
  obtain ⟨ht_Icc, _, hhi_t⟩ := ht
  have hs_Icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht_Icc.2⟩
  refine ⟨hs_Icc, monotoneOn_charFlow hU hc₂ hψ hs_Icc (left_mem_Icc.mpr hab) hr₁ hr₁.1, ?_⟩
  have hle := nonpos_on_Icc_of_end_nonpos_of_pos_at_zero
    (g := fun τ ↦ ψ (r₁, τ) - ξ (b, τ))
    (g' := fun τ ↦ c₂ (ψ (r₁, τ), τ) - c₁ (ξ (b, τ), τ))
    (fun τ hτ ↦ (((hψ.2 r₁ hr₁).2 τ ⟨hτ.1, hτ.2.trans ht_Icc.2⟩).2.fun_sub
      ((hξ.2 b (right_mem_Icc.mpr hab)).2 τ
        ⟨hτ.1, hτ.2.trans ht_Icc.2⟩).2).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ ((hψ.2 r₁ hr₁).2 τ ⟨hτ.1, hτ.2.trans ht_Icc.2⟩).2.fun_sub
      ((hξ.2 b (right_mem_Icc.mpr hab)).2 τ ⟨hτ.1, hτ.2.trans ht_Icc.2⟩).2)
    (fun τ hτ hzero ↦ by
      have hsame : ψ (r₁, τ) = ξ (b, τ) := sub_eq_zero.mp hzero
      rw [hsame]
      exact sub_pos.mpr (hspeed _ ((hξ.2 b (right_mem_Icc.mpr hab)).2 τ
        ⟨hτ.1, hτ.2.trans ht_Icc.2⟩).1))
    (sub_nonpos.mpr hhi_t) s hs
  linarith

/-- **Backward invariance along 1-characteristics `ξ`**: if `(ξ(r₂, t), t) ∈ D([a, b], T)` with
`r₂ ∈ [a, b]`, then `(ξ(r₂, s), s) ∈ D([a, b], T)` for every `s ∈ [0, t]`. -/
theorem backward_mem_domainOfInfluence_xi {c₁ c₂ : ℝ × ℝ → ℝ} {a b T : ℝ} {U : Set (ℝ × ℝ)}
    {ξ ψ : ℝ × ℝ → ℝ} (hab : a ≤ b) (hU : IsOpen U)
    (hc₁ : ContDiffOn ℝ 1 c₁ U) (hc₂ : ContDiffOn ℝ 1 c₂ U)
    (hspeed : ∀ p ∈ U, c₁ p < c₂ p)
    (hξ : IsCharFlow c₁ (Icc a b) T U ξ) (hψ : IsCharFlow c₂ (Icc a b) T U ψ)
    {r₂ t s : ℝ} (hr₂ : r₂ ∈ Icc a b) (ht : (ξ (r₂, t), t) ∈ domainOfInfluence ξ ψ (Icc a b) T)
    (hs : s ∈ Icc 0 t) :
    (ξ (r₂, s), s) ∈ domainOfInfluence ξ ψ (Icc a b) T := by
  rw [domainOfInfluence_Icc_eq hab hU hc₁ hc₂ hspeed hξ hψ] at ht ⊢
  obtain ⟨ht_Icc, hlo_t, _⟩ := ht
  have hs_Icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht_Icc.2⟩
  refine ⟨hs_Icc, ?_, monotoneOn_charFlow hU hc₁ hξ hs_Icc hr₂ (right_mem_Icc.mpr hab) hr₂.2⟩
  have hle := nonpos_on_Icc_of_end_nonpos_of_pos_at_zero
    (g := fun τ ↦ ψ (a, τ) - ξ (r₂, τ))
    (g' := fun τ ↦ c₂ (ψ (a, τ), τ) - c₁ (ξ (r₂, τ), τ))
    (fun τ hτ ↦ (((hψ.2 a (left_mem_Icc.mpr hab)).2 τ ⟨hτ.1, hτ.2.trans ht_Icc.2⟩).2.fun_sub
      ((hξ.2 r₂ hr₂).2 τ ⟨hτ.1, hτ.2.trans ht_Icc.2⟩).2).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ ((hψ.2 a (left_mem_Icc.mpr hab)).2 τ ⟨hτ.1, hτ.2.trans ht_Icc.2⟩).2.fun_sub
      ((hξ.2 r₂ hr₂).2 τ ⟨hτ.1, hτ.2.trans ht_Icc.2⟩).2)
    (fun τ hτ hzero ↦ by
      have hsame : ψ (a, τ) = ξ (r₂, τ) := sub_eq_zero.mp hzero
      rw [hsame]
      exact sub_pos.mpr (hspeed _ ((hξ.2 r₂ hr₂).2 τ ⟨hτ.1, hτ.2.trans ht_Icc.2⟩).1))
    (sub_nonpos.mpr hlo_t) s hs
  linarith

end DomainOfInfluence

/-! ### 4. Unified Compact-Domain Coupled Riccati Sign-Invariance Engine -/

section RiccatiInvariance

/-- **Unified coupled Riccati sign-invariance bootstrap** on `D([a, b], T)`:
Given a `C²` radially symmetric `γ = 3` Euler solution on open `U` with characteristic flows
`ξ, ψ` on `[a, b] × [0, T]`, sign multipliers `sα, sβ ∈ ℝ` with `sα^2 = 1` and `sβ^2 = 1` such
that on `D([a, b], T)` both characteristic speeds are nonzero and the coupling coefficients
`sα * sβ * (m * c₁² / (2 r c₂)) ≥ 0` and `sα * sβ * (m * c₂² / (2 r c₁)) ≥ 0`:
if `0 < sα * α(r, 0)` and `0 < sβ * β(r, 0)` for all `r ∈ [a, b]`, then
`0 < sα * α(p)` and `0 < sβ * β(p)` for all `p ∈ D([a, b], T)`. -/
theorem coupled_riccati_sign_invariance {m K a b T sα sβ : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u ξ ψ : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (hU : IsOpen U) (hK : 0 < K)
    (hsol : IsRadialEulerSolution m K 3 U ρ u)
    (hρ : ContDiffOn ℝ 2 ρ U) (hu : ContDiffOn ℝ 2 u U)
    (hξ : IsCharFlow (charSpeed1 K 3 ρ u) (Icc a b) T U ξ)
    (hψ : IsCharFlow (charSpeed2 K 3 ρ u) (Icc a b) T U ψ)
    (hnonvanish : ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T,
      charSpeed1 K 3 ρ u p ≠ 0 ∧ charSpeed2 K 3 ρ u p ≠ 0)
    (hcoup : ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T,
      0 ≤ sα * sβ * (m * (charSpeed1 K 3 ρ u p) ^ 2 / (2 * p.1 * charSpeed2 K 3 ρ u p)) ∧
      0 ≤ sα * sβ * (m * (charSpeed2 K 3 ρ u p) ^ 2 / (2 * p.1 * charSpeed1 K 3 ρ u p)))
    (hsα_sq : sα ^ 2 = 1) (hsβ_sq : sβ ^ 2 = 1)
    (hinit : ∀ r ∈ Icc a b,
      0 < sα * gradAlpha m K 3 ρ u (r, 0) ∧ 0 < sβ * gradBeta m K 3 ρ u (r, 0)) :
    ∀ p ∈ domainOfInfluence ξ ψ (Icc a b) T,
      0 < sα * gradAlpha m K 3 ρ u p ∧ 0 < sβ * gradBeta m K 3 ρ u p := by
  set c₁ := charSpeed1 K 3 ρ u
  set c₂ := charSpeed2 K 3 ρ u
  set α := gradAlpha m K 3 ρ u
  set β := gradBeta m K 3 ρ u
  set D := domainOfInfluence ξ ψ (Icc a b) T
  have hc₁_c1 : ContDiffOn ℝ 1 c₁ U :=
    (contDiffOn_charSpeed1_gamma_three hρ hu).of_le (by norm_num)
  have hc₂_c1 : ContDiffOn ℝ 1 c₂ U :=
    (contDiffOn_charSpeed2_gamma_three hρ hu).of_le (by norm_num)
  have hspeed : ∀ p ∈ U, c₁ p < c₂ p := fun p hp ↦
    charSpeed1_lt_charSpeed2 hK (by norm_num) (hsol p hp).2.1
  have hD_sub : D ⊆ U := domainOfInfluence_subset_of_isCharFlow hξ
  have hD_compact : IsCompact D :=
    isCompact_domainOfInfluence_Icc hab hT hU hc₁_c1 hc₂_c1 hspeed hξ hψ
  have hα_cont : ContinuousOn α D := fun p hp ↦
    (differentiableAt_gradAlpha_gamma_three hU hsol hρ hu (hD_sub hp)
      (hnonvanish p hp).2).continuousAt.continuousWithinAt
  have hβ_cont : ContinuousOn β D := fun p hp ↦
    (differentiableAt_gradBeta_gamma_three hU hsol hρ hu (hD_sub hp)
      (hnonvanish p hp).1).continuousAt.continuousWithinAt
  let E : Set (ℝ × ℝ) := D ∩ {p | sα * α p ≤ 0 ∨ sβ * β p ≤ 0}
  by_contra hnot
  push Not at hnot
  have hE_ne : E.Nonempty := by
    obtain ⟨p, hpD, hbad⟩ := hnot
    by_cases h1 : sα * α p ≤ 0
    · exact ⟨p, hpD, Or.inl h1⟩
    · push Not at h1
      exact ⟨p, hpD, Or.inr (hbad h1)⟩
  have hE_closed : IsClosed E := by
    have hE1 : IsClosed (D ∩ {p | sα * α p ≤ 0}) :=
      (continuousOn_const.mul hα_cont).preimage_isClosed_of_isClosed
        hD_compact.isClosed isClosed_Iic
    have hE2 : IsClosed (D ∩ {p | sβ * β p ≤ 0}) :=
      (continuousOn_const.mul hβ_cont).preimage_isClosed_of_isClosed
        hD_compact.isClosed isClosed_Iic
    have heq : E = (D ∩ {p | sα * α p ≤ 0}) ∪ (D ∩ {p | sβ * β p ≤ 0}) := by
      ext p; simp only [E, mem_inter_iff, mem_union, mem_ofPred_eq]; tauto
    rw [heq]; exact hE1.union hE2
  have hE_compact : IsCompact E := hD_compact.of_isClosed_subset hE_closed inter_subset_left
  obtain ⟨⟨r₀, t₀⟩, hE_mem, hmin⟩ := hE_compact.exists_isMinOn hE_ne continuousOn_snd
  obtain ⟨ht₀_Icc, r₁, hr₁, r₂, hr₂, hψr₀, hξr₀⟩ := hE_mem.1
  have hnonneg_before : ∀ p ∈ D, p.2 < t₀ → 0 ≤ sα * α p ∧ 0 ≤ sβ * β p := by
    intro p hpD hlt
    by_contra hbad
    have hpE : p ∈ E := by
      refine ⟨hpD, ?_⟩
      by_cases h1 : sα * α p ≤ 0
      · exact Or.inl h1
      · push Not at h1
        exact Or.inr (le_of_not_gt fun h2 ↦ hbad ⟨h1.le, h2.le⟩)
    exact (hmin hpE).not_gt hlt
  -- Step A: Integrating factor along ψ(r₁, ·) on [0, t₀] gives 0 < sα * α(r₀, t₀)
  have hα_pos : 0 < sα * α (r₀, t₀) := by
    let fA : ℝ → ℝ := fun s ↦ sα * α (ψ (r₁, s), s)
    let qA : ℝ → ℝ := fun s ↦
      α (ψ (r₁, s), s) +
        m * (c₁ (ψ (r₁, s), s)) ^ 2 / (2 * ψ (r₁, s) * c₂ (ψ (r₁, s), s))
    have hψ_mem : ∀ s ∈ Icc 0 t₀, (ψ (r₁, s), s) ∈ D := fun s hs ↦
      backward_mem_domainOfInfluence_psi hab hU hc₁_c1 hc₂_c1 hspeed hξ hψ hr₁
        (by rw [hψr₀]; exact hE_mem.1) hs
    have hψ_cont : ContinuousOn (fun s ↦ (ψ (r₁, s), s)) (Icc 0 t₀) :=
      (hψ.1.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s (hs : s ∈ Icc 0 t₀) ↦ ⟨hr₁, ⟨hs.1, hs.2.trans ht₀_Icc.2⟩⟩)).prodMk continuousOn_id
    have hfA_cont : ContinuousOn fA (Icc 0 t₀) :=
      continuousOn_const.mul (hα_cont.comp hψ_cont hψ_mem)
    have hqA_cont : ContinuousOn qA (Icc 0 t₀) := by
      have hc1_c : ContinuousOn (fun s ↦ c₁ (ψ (r₁, s), s)) (Icc 0 t₀) :=
        hc₁_c1.continuousOn.comp hψ_cont (fun s hs ↦ hD_sub (hψ_mem s hs))
      have hc2_c : ContinuousOn (fun s ↦ c₂ (ψ (r₁, s), s)) (Icc 0 t₀) :=
        hc₂_c1.continuousOn.comp hψ_cont (fun s hs ↦ hD_sub (hψ_mem s hs))
      have hψ1_c : ContinuousOn (fun s ↦ ψ (r₁, s)) (Icc 0 t₀) :=
        continuous_fst.comp_continuousOn hψ_cont
      exact (hα_cont.comp hψ_cont hψ_mem).add
        ((continuousOn_const.mul (hc1_c.pow 2)).div
          ((continuousOn_const.mul hψ1_c).mul hc2_c)
          (fun s hs ↦ by
            have hD := hψ_mem s hs
            have hr_pos : 0 < ψ (r₁, s) := (hsol _ (hD_sub hD)).1
            have hc2_ne : c₂ (ψ (r₁, s), s) ≠ 0 := (hnonvanish _ hD).2
            exact mul_ne_zero (mul_ne_zero two_ne_zero hr_pos.ne') hc2_ne))
    have hgron := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht₀_Icc.1
      (f := fA)
      (f' := fun s ↦ sα * (-(α (ψ (r₁, s), s)) ^ 2 +
        (m * (c₁ (ψ (r₁, s), s)) ^ 2 / (2 * ψ (r₁, s) * c₂ (ψ (r₁, s), s))) *
          (β (ψ (r₁, s), s) - α (ψ (r₁, s), s))))
      (q := qA)
      hfA_cont (hqA_cont.mono Ioo_subset_Icc_self)
      (hqA_cont.intervalIntegrable_of_Icc ht₀_Icc.1)
      (fun s hs ↦ by
        have hsD := hψ_mem s (Ioo_subset_Icc_self hs)
        have hnv := hnonvanish _ hsD
        have hfl := (hψ.2 r₁ hr₁).2 s ⟨hs.1.le, hs.2.le.trans ht₀_Icc.2⟩
        exact (hasDerivAt_gradAlpha_along_flow hU hK hsol hρ hu hfl.1 hnv.1 hnv.2 hfl.2).const_mul
          sα)
      (fun s hs ↦ by
        have hsD := hψ_mem s (Ioo_subset_Icc_self hs)
        have hB_nn : 0 ≤ sβ * β (ψ (r₁, s), s) := (hnonneg_before _ hsD hs.2).2
        have hcp := (hcoup _ hsD).1
        have hterm : 0 ≤ (sα * sβ *
            (m * (c₁ (ψ (r₁, s), s)) ^ 2 / (2 * ψ (r₁, s) * c₂ (ψ (r₁, s), s)))) *
            (sβ * β (ψ (r₁, s), s)) := mul_nonneg hcp hB_nn
        have hident : sα * (-(α (ψ (r₁, s), s)) ^ 2 +
            (m * (c₁ (ψ (r₁, s), s)) ^ 2 / (2 * ψ (r₁, s) * c₂ (ψ (r₁, s), s))) *
              (β (ψ (r₁, s), s) - α (ψ (r₁, s), s))) +
            qA s * fA s =
            (sα * sβ *
              (m * (c₁ (ψ (r₁, s), s)) ^ 2 / (2 * ψ (r₁, s) * c₂ (ψ (r₁, s), s)))) *
              (sβ * β (ψ (r₁, s), s)) := by
          dsimp only [qA, fA]
          calc _ = sβ ^ 2 * (sα * (m * c₁ (ψ (r₁, s), s) ^ 2 /
                (2 * ψ (r₁, s) * c₂ (ψ (r₁, s), s))) * β (ψ (r₁, s), s)) := by
                rw [hsβ_sq]; ring
            _ = _ := by ring
        linarith)
    have hfA0 : 0 < fA 0 := by
      dsimp only [fA]; rw [(hψ.2 r₁ hr₁).1]; exact (hinit r₁ hr₁).1
    have hft : fA t₀ = sα * α (r₀, t₀) := by dsimp only [fA]; rw [hψr₀]
    rw [hft] at hgron
    exact (mul_pos hfA0 (Real.exp_pos _)).trans_le hgron
  -- Step B: Integrating factor along ξ(r₂, ·) on [0, t₀] gives 0 < sβ * β(r₀, t₀)
  have hβ_pos : 0 < sβ * β (r₀, t₀) := by
    let fB : ℝ → ℝ := fun s ↦ sβ * β (ξ (r₂, s), s)
    let qB : ℝ → ℝ := fun s ↦
      β (ξ (r₂, s), s) +
        m * (c₂ (ξ (r₂, s), s)) ^ 2 / (2 * ξ (r₂, s) * c₁ (ξ (r₂, s), s))
    have hξ_mem : ∀ s ∈ Icc 0 t₀, (ξ (r₂, s), s) ∈ D := fun s hs ↦
      backward_mem_domainOfInfluence_xi hab hU hc₁_c1 hc₂_c1 hspeed hξ hψ hr₂
        (by rw [hξr₀]; exact hE_mem.1) hs
    have hξ_cont : ContinuousOn (fun s ↦ (ξ (r₂, s), s)) (Icc 0 t₀) :=
      (hξ.1.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s (hs : s ∈ Icc 0 t₀) ↦ ⟨hr₂, ⟨hs.1, hs.2.trans ht₀_Icc.2⟩⟩)).prodMk continuousOn_id
    have hfB_cont : ContinuousOn fB (Icc 0 t₀) :=
      continuousOn_const.mul (hβ_cont.comp hξ_cont hξ_mem)
    have hqB_cont : ContinuousOn qB (Icc 0 t₀) := by
      have hc1_c : ContinuousOn (fun s ↦ c₁ (ξ (r₂, s), s)) (Icc 0 t₀) :=
        hc₁_c1.continuousOn.comp hξ_cont (fun s hs ↦ hD_sub (hξ_mem s hs))
      have hc2_c : ContinuousOn (fun s ↦ c₂ (ξ (r₂, s), s)) (Icc 0 t₀) :=
        hc₂_c1.continuousOn.comp hξ_cont (fun s hs ↦ hD_sub (hξ_mem s hs))
      have hξ1_c : ContinuousOn (fun s ↦ ξ (r₂, s)) (Icc 0 t₀) :=
        continuous_fst.comp_continuousOn hξ_cont
      exact (hβ_cont.comp hξ_cont hξ_mem).add
        ((continuousOn_const.mul (hc2_c.pow 2)).div
          ((continuousOn_const.mul hξ1_c).mul hc1_c)
          (fun s hs ↦ by
            have hD := hξ_mem s hs
            have hr_pos : 0 < ξ (r₂, s) := (hsol _ (hD_sub hD)).1
            have hc1_ne : c₁ (ξ (r₂, s), s) ≠ 0 := (hnonvanish _ hD).1
            exact mul_ne_zero (mul_ne_zero two_ne_zero hr_pos.ne') hc1_ne))
    have hgron := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht₀_Icc.1
      (f := fB)
      (f' := fun s ↦ sβ * (-(β (ξ (r₂, s), s)) ^ 2 +
        (m * (c₂ (ξ (r₂, s), s)) ^ 2 / (2 * ξ (r₂, s) * c₁ (ξ (r₂, s), s))) *
          (α (ξ (r₂, s), s) - β (ξ (r₂, s), s))))
      (q := qB)
      hfB_cont (hqB_cont.mono Ioo_subset_Icc_self)
      (hqB_cont.intervalIntegrable_of_Icc ht₀_Icc.1)
      (fun s hs ↦ by
        have hsD := hξ_mem s (Ioo_subset_Icc_self hs)
        have hnv := hnonvanish _ hsD
        have hfl := (hξ.2 r₂ hr₂).2 s ⟨hs.1.le, hs.2.le.trans ht₀_Icc.2⟩
        exact (hasDerivAt_gradBeta_along_flow hU hK hsol hρ hu hfl.1 hnv.1 hnv.2 hfl.2).const_mul
          sβ)
      (fun s hs ↦ by
        have hsD := hξ_mem s (Ioo_subset_Icc_self hs)
        have hA_nn : 0 ≤ sα * α (ξ (r₂, s), s) := (hnonneg_before _ hsD hs.2).1
        have hcp := (hcoup _ hsD).2
        have hterm : 0 ≤ (sα * sβ *
            (m * (c₂ (ξ (r₂, s), s)) ^ 2 / (2 * ξ (r₂, s) * c₁ (ξ (r₂, s), s)))) *
            (sα * α (ξ (r₂, s), s)) := mul_nonneg hcp hA_nn
        have hident : sβ * (-(β (ξ (r₂, s), s)) ^ 2 +
            (m * (c₂ (ξ (r₂, s), s)) ^ 2 / (2 * ξ (r₂, s) * c₁ (ξ (r₂, s), s))) *
              (α (ξ (r₂, s), s) - β (ξ (r₂, s), s))) +
            qB s * fB s =
            (sα * sβ *
              (m * (c₂ (ξ (r₂, s), s)) ^ 2 / (2 * ξ (r₂, s) * c₁ (ξ (r₂, s), s)))) *
              (sα * α (ξ (r₂, s), s)) := by
          dsimp only [qB, fB]
          calc _ = sα ^ 2 * (sβ * (m * c₂ (ξ (r₂, s), s) ^ 2 /
                (2 * ξ (r₂, s) * c₁ (ξ (r₂, s), s))) * α (ξ (r₂, s), s)) := by
                rw [hsα_sq]; ring
            _ = _ := by ring
        linarith)
    have hfB0 : 0 < fB 0 := by
      dsimp only [fB]; rw [(hξ.2 r₂ hr₂).1]; exact (hinit r₂ hr₂).2
    have hft : fB t₀ = sβ * β (r₀, t₀) := by dsimp only [fB]; rw [hξr₀]
    rw [hft] at hgron
    exact (mul_pos hfB0 (Real.exp_pos _)).trans_le hgron
  rcases hE_mem.2 with hbad | hbad <;> linarith

end RiccatiInvariance

end Papers.arxiv_2603_09929
