module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Valyou, Jeremy Brandman, Sanghyun
   Lee, "Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
   approach", arXiv:2607.03407 (v1), https://arxiv.org/abs/2607.03407v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2607_03407.MaxSpeedAndProjection
public import Papers.arxiv_2607_03407.UnitSpeedPaths

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Dependent Travel Time via Carathéodory ODEs

Formalization of time-dependent current and ensemble regularity, the $L^1$-Carathéodory–Lipschitz
travel-time ODE along piecewise-$C^1$ arc-length paths, regularity, two-sided uniform travel-time
bounds, reduction to time-independent travel integrals, prefix truncation, time-shifted Bellman
concatenation laws, and directional/tail derivative limits from Sections 2.3 and 2.5 of
Jonathan Valyou, Jeremy Brandman, and Sanghyun Lee,
*Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi approach*
(`arXiv:2607.03407v1`), verified under standard Lean axioms.

## Main declarations

- **Current & ensemble regularity**: `Papers.arxiv_2607_03407.IsCurrentRegularOn`,
  `Papers.arxiv_2607_03407.IsEnsembleRegularOn` (with `_def`, `_iff`, accessors, time shift,
  and joint spatial–temporal continuity).
- **Carathéodory ODE & travel time**:
  `Papers.arxiv_2607_03407.isCaratheodoryLipschitzOn_inv_maxGroundSpeed`,
  `Papers.arxiv_2607_03407.timeDepTravelFun`, `Papers.arxiv_2607_03407.timeDepTravelTime`,
  `Papers.arxiv_2607_03407.timeDepTravelFun_zero`,
  `Papers.arxiv_2607_03407.timeDepTravelTime_trivial`,
  `Papers.arxiv_2607_03407.timeDepTravelFun_eq_add_intervalIntegral`,
  `Papers.arxiv_2607_03407.continuousOn_timeDepTravelFun`,
  `Papers.arxiv_2607_03407.absolutelyContinuousOnInterval_timeDepTravelFun`,
  `Papers.arxiv_2607_03407.ae_hasDerivAt_timeDepTravelFun`.
- **Bounds, truncation, and Bellman composition**:
  `Papers.arxiv_2607_03407.timeDepTravelTime_bounds`,
  `Papers.arxiv_2607_03407.timeDepTravelTime_nonneg`,
  `Papers.arxiv_2607_03407.timeDepTravelFun_eq_indepTravel`,
  `Papers.arxiv_2607_03407.timeDepTravelFun_take`,
  `Papers.arxiv_2607_03407.timeDepTravelTime_take`,
  `Papers.arxiv_2607_03407.timeDepTravelFun_concat_left`,
  `Papers.arxiv_2607_03407.timeDepTravelFun_concat_right`,
  `Papers.arxiv_2607_03407.timeDepTravelFun_concat`,
  `Papers.arxiv_2607_03407.timeDepTravelTime_concat`.
- **Segment & tail derivative limits**:
  `Papers.arxiv_2607_03407.tendsto_timeDepTravelTime_straight_div_of_hseg`,
  `Papers.arxiv_2607_03407.tendsto_timeDepTravelTime_straight_div_of_tendsto`,
  `Papers.arxiv_2607_03407.tendsto_timeDepTravelTime_straight_div`,
  `Papers.arxiv_2607_03407.tendsto_timeDepTravelTime_tail_div`.

## Source correspondence

Anchored to `SpringerJournal/revision_v1_nocolor_nocomments.tex`
(`arXiv:2607.03407v1`, Sections 2.3–2.5: `\label{sec:mrt}`, `\eqref{eq:weighted-time}`,
`\eqref{eqn:speed}`, `\eqref{eqn:unc-hj}`).

## Formalization Notes

None.
-/

public section

open InnerProductSpace ProbabilityTheory

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2607_03407

/-! ### 1. Time-dependent current and ensemble regularity -/

section CurrentRegularity

/-- Regularity predicate on `Ω` for a time-dependent ocean current `vc`: uniform speed bound
`‖vc x t‖ ≤ r < sMax`, spatial continuity on `Ω` at every time `t`, and uniform temporal
Lipschitz constant `K`. -/
def IsCurrentRegularOn (Ω : Set (EuclideanSpace ℝ (Fin 2))) (sMax r K : ℝ)
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  r < sMax ∧ (∀ x ∈ Ω, ∀ t : ℝ, ‖vc x t‖ ≤ r) ∧
    (∀ t : ℝ, ContinuousOn (fun x ↦ vc x t) Ω) ∧
    (∀ x ∈ Ω, ∀ t₁ t₂ : ℝ, ‖vc x t₁ - vc x t₂‖ ≤ K * |t₁ - t₂|)

/-- Definitional characterization of `Papers.arxiv_2607_03407.IsCurrentRegularOn`. -/
theorem isCurrentRegularOn_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (sMax r K : ℝ)
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsCurrentRegularOn Ω sMax r K vc =
      (r < sMax ∧ (∀ x ∈ Ω, ∀ t : ℝ, ‖vc x t‖ ≤ r) ∧
        (∀ t : ℝ, ContinuousOn (fun x ↦ vc x t) Ω) ∧
        (∀ x ∈ Ω, ∀ t₁ t₂ : ℝ, ‖vc x t₁ - vc x t₂‖ ≤ K * |t₁ - t₂|)) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_03407.IsCurrentRegularOn`. -/
@[simp, grind =]
lemma isCurrentRegularOn_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))} {sMax r K : ℝ}
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsCurrentRegularOn Ω sMax r K vc ↔
      r < sMax ∧ (∀ x ∈ Ω, ∀ t : ℝ, ‖vc x t‖ ≤ r) ∧
        (∀ t : ℝ, ContinuousOn (fun x ↦ vc x t) Ω) ∧
        (∀ x ∈ Ω, ∀ t₁ t₂ : ℝ, ‖vc x t₁ - vc x t₂‖ ≤ K * |t₁ - t₂|) :=
  Iff.rfl

section RegularAccessors

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} {sMax r K : ℝ}
  {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- Subcritical current bound `r < sMax` from `IsCurrentRegularOn`. -/
lemma IsCurrentRegularOn.lt (h : IsCurrentRegularOn Ω sMax r K vc) : r < sMax := h.1

/-- Uniform current norm bound `‖vc x t‖ ≤ r` on `Ω × ℝ`. -/
lemma IsCurrentRegularOn.norm_le (h : IsCurrentRegularOn Ω sMax r K vc)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) (t : ℝ) : ‖vc x t‖ ≤ r :=
  h.2.1 x hx t

/-- Spatial continuity of `x ↦ vc x t` on `Ω` at each fixed time `t`. -/
lemma IsCurrentRegularOn.continuousOn (h : IsCurrentRegularOn Ω sMax r K vc) (t : ℝ) :
    ContinuousOn (fun x ↦ vc x t) Ω :=
  h.2.2.1 t

/-- Uniform temporal Lipschitz bound `‖vc x t₁ - vc x t₂‖ ≤ K * |t₁ - t₂|` on `Ω`. -/
lemma IsCurrentRegularOn.lipschitz (h : IsCurrentRegularOn Ω sMax r K vc)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) (t₁ t₂ : ℝ) :
    ‖vc x t₁ - vc x t₂‖ ≤ K * |t₁ - t₂| :=
  h.2.2.2 x hx t₁ t₂

/-- Nonnegativity of the temporal Lipschitz constant `K` whenever `Ω` is nonempty. -/
lemma IsCurrentRegularOn.lipschitz_nonneg (h : IsCurrentRegularOn Ω sMax r K vc)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) : 0 ≤ K := by
  simpa only [sub_zero, abs_one, mul_one] using (norm_nonneg _).trans (h.lipschitz hx 1 0)

/-- Time-shift invariance of `Papers.arxiv_2607_03407.IsCurrentRegularOn`. -/
lemma IsCurrentRegularOn.shift (h : IsCurrentRegularOn Ω sMax r K vc) (t₀ : ℝ) :
    IsCurrentRegularOn Ω sMax r K (fun x t ↦ vc x (t₀ + t)) :=
  ⟨h.lt, fun _ hx t ↦ h.norm_le hx (t₀ + t), fun t ↦ h.continuousOn (t₀ + t),
    fun _ hx t₁ t₂ ↦ by
      simpa only [add_sub_add_left_eq_sub] using h.lipschitz hx (t₀ + t₁) (t₀ + t₂)⟩

/-- Joint filter convergence of `vc (y a) (τ a)` to `vc x t₀` when `y a → x` inside `Ω` and
`τ a → t₀`. -/
theorem IsCurrentRegularOn.tendsto_vc (h : IsCurrentRegularOn Ω sMax r K vc)
    {α : Type*} {l : Filter α} {y : α → EuclideanSpace ℝ (Fin 2)} {τ : α → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hx : x ∈ Ω) (hy_mem : ∀ᶠ a in l, y a ∈ Ω)
    (hy : Tendsto y l (𝓝 x)) (ht : Tendsto τ l (𝓝 t₀)) :
    Tendsto (fun a ↦ vc (y a) (τ a)) l (𝓝 (vc x t₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ a in l, ‖vc (y a) (τ a) - vc x t₀‖ ≤
      K * |τ a - t₀| + ‖vc (y a) t₀ - vc x t₀‖ := by
    filter_upwards [hy_mem] with a ha
    calc
      ‖vc (y a) (τ a) - vc x t₀‖
        = ‖(vc (y a) (τ a) - vc (y a) t₀) + (vc (y a) t₀ - vc x t₀)‖ := by abel_nf
      _ ≤ ‖vc (y a) (τ a) - vc (y a) t₀‖ + ‖vc (y a) t₀ - vc x t₀‖ := norm_add_le _ _
      _ ≤ K * |τ a - t₀| + ‖vc (y a) t₀ - vc x t₀‖ := by
          gcongr; exact h.lipschitz ha (τ a) t₀
  have ht_lim : Tendsto (fun a ↦ K * |τ a - t₀|) l (𝓝 0) := by
    have hmul : Tendsto (fun a ↦ K * |τ a - t₀|) l (𝓝 (K * |t₀ - t₀|)) :=
      (tendsto_const_nhds (x := K)).mul (ht.sub (tendsto_const_nhds (x := t₀))).abs
    rwa [sub_self, abs_zero, mul_zero] at hmul
  have hy_lim : Tendsto (fun a ↦ ‖vc (y a) t₀ - vc x t₀‖) l (𝓝 0) := by
    have hyw : Tendsto y l (𝓝[Ω] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy hy_mem
    exact tendsto_iff_norm_sub_tendsto_zero.mp ((h.continuousOn t₀ x hx).tendsto.comp hyw)
  have hsum : Tendsto (fun a ↦ K * |τ a - t₀| + ‖vc (y a) t₀ - vc x t₀‖) l (𝓝 0) := by
    have h0 := ht_lim.add hy_lim
    rwa [add_zero] at h0
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hsum

/-- Joint continuity within `Ω ×ˢ Set.univ` at any `(x, t₀)` with `x ∈ Ω`. -/
theorem IsCurrentRegularOn.continuousWithinAt_joint (h : IsCurrentRegularOn Ω sMax r K vc)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) (t₀ : ℝ) :
    ContinuousWithinAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ vc p.1 p.2)
      (Ω ×ˢ Set.univ) (x, t₀) :=
  h.tendsto_vc hx (eventually_mem_nhdsWithin.mono fun _ hp ↦ hp.1)
    (continuous_fst.continuousWithinAt.tendsto) (continuous_snd.continuousWithinAt.tendsto)

/-- Joint continuity of `(x, t) ↦ vc x t` on `Ω ×ˢ Set.univ`. -/
theorem IsCurrentRegularOn.continuousOn_prod (h : IsCurrentRegularOn Ω sMax r K vc) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ vc p.1 p.2) (Ω ×ˢ Set.univ) :=
  fun p hp ↦ h.continuousWithinAt_joint hp.1 p.2

/-- Joint continuity at `(x, t₀)` whenever `Ω` is a neighborhood of `x`. -/
theorem IsCurrentRegularOn.continuousAt_joint (h : IsCurrentRegularOn Ω sMax r K vc)
    {x : EuclideanSpace ℝ (Fin 2)} (hΩ : Ω ∈ 𝓝 x) (t₀ : ℝ) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ vc p.1 p.2) (x, t₀) :=
  (h.continuousWithinAt_joint (mem_of_mem_nhds hΩ) t₀).continuousAt
    (mem_nhds_prod_iff.mpr ⟨Ω, hΩ, Set.univ, Filter.univ_mem, Subset.rfl⟩)

end RegularAccessors

/-- Ensemble regularity predicate on `Ω` for `n` time-dependent ocean current models `vc i`. -/
def IsEnsembleRegularOn {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 2))) (sMax r K : ℝ)
    (vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  r < sMax ∧ ∀ i : Fin n, IsCurrentRegularOn Ω sMax r K (vc i)

/-- Definitional characterization of `Papers.arxiv_2607_03407.IsEnsembleRegularOn`. -/
theorem isEnsembleRegularOn_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 2))) (sMax r K : ℝ)
    (vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsEnsembleRegularOn Ω sMax r K vc =
      (r < sMax ∧ ∀ i : Fin n, IsCurrentRegularOn Ω sMax r K (vc i)) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_03407.IsEnsembleRegularOn`. -/
@[simp, grind =]
lemma isEnsembleRegularOn_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {sMax r K : ℝ} {vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsEnsembleRegularOn Ω sMax r K vc ↔
      r < sMax ∧ ∀ i : Fin n, IsCurrentRegularOn Ω sMax r K (vc i) :=
  Iff.rfl

section EnsembleAccessors

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} {sMax r K : ℝ}
  {vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- Subcritical current bound `r < sMax` from `IsEnsembleRegularOn`. -/
lemma IsEnsembleRegularOn.lt (h : IsEnsembleRegularOn Ω sMax r K vc) : r < sMax := h.1

/-- Extract `IsCurrentRegularOn` for ensemble member `i : Fin n`. -/
lemma IsEnsembleRegularOn.member (h : IsEnsembleRegularOn Ω sMax r K vc) (i : Fin n) :
    IsCurrentRegularOn Ω sMax r K (vc i) :=
  h.2 i

end EnsembleAccessors

end CurrentRegularity

/-! ### 2. Carathéodory–Lipschitz regularity and travel-time ODE -/

section CaratheodoryTravelTime

private lemma continuousAt_inv_maxGroundSpeed_comp {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (γ : UnitSpeedPath Ω) {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax r s : ℝ} (hv_cont : ContinuousOn v Ω) (hr : r < sMax) (hv_bound : ∀ x ∈ Ω, ‖v x‖ ≤ r)
    (hs : s ∈ Ioo 0 γ.len \ (γ.breaks : Set ℝ)) :
    ContinuousAt (fun σ ↦ (maxGroundSpeed (γ.angle σ) (v (γ.curve σ)) sMax)⁻¹) s := by
  have hv_cw : ContinuousWithinAt (fun σ ↦ v (γ.curve σ)) (Icc 0 γ.len) s :=
    (hv_cont (γ.curve s) (γ.mem_domain s (Ioo_subset_Icc_self hs.1))).comp
      (γ.continuousOn_curve s (Ioo_subset_Icc_self hs.1)) fun σ hσ ↦ γ.mem_domain σ hσ
  have hspd_pos : 0 < maxGroundSpeed (γ.angle s) (v (γ.curve s)) sMax :=
    maxGroundSpeed_pos_of_norm_lt _
      ((hv_bound _ (γ.mem_domain s (Ioo_subset_Icc_self hs.1))).trans_lt hr)
  exact ((continuous_maxGroundSpeed sMax).continuousAt.comp
    ((γ.continuousAt_angle_off_breaks s hs).prodMk
      (hv_cw.continuousAt (Icc_mem_nhds hs.1.1 hs.1.2)))).inv₀ hspd_pos.ne'

private lemma intervalIntegrable_mono_Icc {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    IntervalIntegrable f volume c d :=
  hf.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hc hd)

private lemma continuousOn_integral_of_intervalIntegrable {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : IntervalIntegrable f volume 0 b) :
    ContinuousOn (fun s ↦ ∫ σ in (0 : ℝ)..s, f σ) (Icc 0 b) := by
  have hint : IntegrableOn f (uIcc 0 b) := by
    rw [uIcc_of_le hb]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mp hf
  have h := intervalIntegral.continuousOn_primitive_interval hint
  rwa [uIcc_of_le hb] at h

private lemma intervalIntegrable_inv_maxGroundSpeed_aux {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {sMax r : ℝ}
    (γ : UnitSpeedPath Ω) (hvc_cont : ContinuousOn vc₀ Ω)
    (hr : r < sMax) (hvc_bound : ∀ x ∈ Ω, ‖vc₀ x‖ ≤ r) :
    IntervalIntegrable
      (fun s ↦ (maxGroundSpeed (γ.angle s) (vc₀ (γ.curve s)) sMax)⁻¹) volume 0 γ.len := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le γ.len_nonneg]
  have hmeas :=
    UnitSpeedPath.aestronglyMeasurable_of_continuousAt_off_finset γ.breaks
      fun s hs ↦ continuousAt_inv_maxGroundSpeed_comp γ hvc_cont hr hvc_bound hs
  refine (integrableOn_const (C := (sMax - r)⁻¹) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hb := inv_maxGroundSpeed_bounds (θ := γ.angle s) hr (hvc_bound _ (γ.mem_domain s hs))
  rw [Real.norm_of_nonneg (inv_pos.mpr hb.2.1 |>.le.trans hb.2.2.1)]
  exact hb.2.2.2

private lemma integral_inv_maxGroundSpeed_bounds {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : UnitSpeedPath Ω} {g : ℝ → EuclideanSpace ℝ (Fin 2)} {sMax r : ℝ}
    (hr : r < sMax) (hg : ∀ s ∈ Icc 0 γ.len, ‖g s‖ ≤ r)
    (hint : IntervalIntegrable
      (fun s ↦ (maxGroundSpeed (γ.angle s) (g s) sMax)⁻¹) volume 0 γ.len) :
    γ.len / (sMax + r) ≤
        ∫ s in (0 : ℝ)..γ.len, (maxGroundSpeed (γ.angle s) (g s) sMax)⁻¹ ∧
      ∫ s in (0 : ℝ)..γ.len, (maxGroundSpeed (γ.angle s) (g s) sMax)⁻¹ ≤
        γ.len / (sMax - r) :=
  ⟨by simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← div_eq_mul_inv] using
      intervalIntegral.integral_mono_on γ.len_nonneg intervalIntegrable_const hint
        fun s hs ↦ (inv_maxGroundSpeed_bounds hr (hg s hs)).2.2.1,
    by simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← div_eq_mul_inv] using
      intervalIntegral.integral_mono_on γ.len_nonneg hint intervalIntegrable_const
        fun s hs ↦ (inv_maxGroundSpeed_bounds hr (hg s hs)).2.2.2⟩

private lemma abs_inv_maxGroundSpeed_sub_le {θ sMax r : ℝ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hr : r < sMax) (hv₁ : ‖v₁‖ ≤ r) (hv₂ : ‖v₂‖ ≤ r) :
    |(maxGroundSpeed θ v₁ sMax)⁻¹ - (maxGroundSpeed θ v₂ sMax)⁻¹| ≤
      ((1 + r / Real.sqrt (sMax ^ 2 - r ^ 2)) / (sMax - r) ^ 2) * ‖v₁ - v₂‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg v₁).trans hv₁
  have hsr_pos : 0 < sMax - r := sub_pos.mpr hr
  have hsq_pos : 0 < sMax ^ 2 - r ^ 2 := by nlinarith
  have hsqrt_r_pos : 0 < Real.sqrt (sMax ^ 2 - r ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hb_bound : ∀ {v : EuclideanSpace ℝ (Fin 2)}, ‖v‖ ≤ r → |⟪v, polarTanVec θ⟫_ℝ| ≤ r :=
    fun {v} hv ↦ by
      have h := abs_real_inner_le_norm v (polarTanVec θ)
      rw [norm_polarTanVec, mul_one] at h; exact h.trans hv
  have hb₁ := hb_bound hv₁
  have hb₂ := hb_bound hv₂
  have hsq_b : ∀ {x : ℝ}, |x| ≤ r → x ^ 2 ≤ r ^ 2 :=
    fun h ↦ sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  set R₁ := Real.sqrt (sMax ^ 2 - ⟪v₁, polarTanVec θ⟫_ℝ ^ 2)
  set R₂ := Real.sqrt (sMax ^ 2 - ⟪v₂, polarTanVec θ⟫_ℝ ^ 2)
  have hR₁_lo : Real.sqrt (sMax ^ 2 - r ^ 2) ≤ R₁ := Real.sqrt_le_sqrt (by linarith [hsq_b hb₁])
  have hR₂_lo : Real.sqrt (sMax ^ 2 - r ^ 2) ≤ R₂ := Real.sqrt_le_sqrt (by linarith [hsq_b hb₂])
  have hdiff_R : (R₁ - R₂) * (R₁ + R₂) =
      (⟪v₂, polarTanVec θ⟫_ℝ - ⟪v₁, polarTanVec θ⟫_ℝ) *
        (⟪v₂, polarTanVec θ⟫_ℝ + ⟪v₁, polarTanVec θ⟫_ℝ) := by
    rw [mul_comm (R₁ - R₂), ← sq_sub_sq, Real.sq_sqrt (by linarith [hsq_b hb₁]),
      Real.sq_sqrt (by linarith [hsq_b hb₂])]; ring
  have hb_diff : |⟪v₂, polarTanVec θ⟫_ℝ - ⟪v₁, polarTanVec θ⟫_ℝ| ≤ ‖v₁ - v₂‖ := by
    rw [← inner_sub_left, norm_sub_rev v₁ v₂]
    simpa only [norm_polarTanVec, mul_one] using abs_real_inner_le_norm (v₂ - v₁) (polarTanVec θ)
  have hR_lip : |R₁ - R₂| ≤ (r / Real.sqrt (sMax ^ 2 - r ^ 2)) * ‖v₁ - v₂‖ := by
    have hmul : |R₁ - R₂| * (R₁ + R₂) ≤ ‖v₁ - v₂‖ * (2 * r) := by
      rw [← abs_of_pos (by linarith : 0 < R₁ + R₂), ← abs_mul, hdiff_R, abs_mul]
      exact mul_le_mul hb_diff ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
        (norm_nonneg _)
    have h1 : |R₁ - R₂| * (2 * Real.sqrt (sMax ^ 2 - r ^ 2)) ≤ ‖v₁ - v₂‖ * (2 * r) :=
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans hmul
    rw [← le_div_iff₀ (by positivity)] at h1
    refine h1.trans_eq ?_
    field_simp [hsqrt_r_pos.ne']
  have ha_diff : |⟪v₁, polarUnitVec θ⟫_ℝ - ⟪v₂, polarUnitVec θ⟫_ℝ| ≤ ‖v₁ - v₂‖ := by
    rw [← inner_sub_left]
    simpa only [norm_polarUnitVec, mul_one] using abs_real_inner_le_norm (v₁ - v₂) (polarUnitVec θ)
  have hspd_lip : |maxGroundSpeed θ v₁ sMax - maxGroundSpeed θ v₂ sMax| ≤
      (1 + r / Real.sqrt (sMax ^ 2 - r ^ 2)) * ‖v₁ - v₂‖ := by
    rw [show maxGroundSpeed θ v₁ sMax - maxGroundSpeed θ v₂ sMax =
        (⟪v₁, polarUnitVec θ⟫_ℝ - ⟪v₂, polarUnitVec θ⟫_ℝ) + (R₁ - R₂) by
      simp [maxGroundSpeed_apply, R₁, R₂]; ring]
    calc |⟪v₁, polarUnitVec θ⟫_ℝ - ⟪v₂, polarUnitVec θ⟫_ℝ + (R₁ - R₂)|
      _ ≤ |⟪v₁, polarUnitVec θ⟫_ℝ - ⟪v₂, polarUnitVec θ⟫_ℝ| + |R₁ - R₂| := abs_add_le _ _
      _ ≤ (1 + r / Real.sqrt (sMax ^ 2 - r ^ 2)) * ‖v₁ - v₂‖ := by
          linarith [add_le_add ha_diff hR_lip]
  have hspd_lo : ∀ {v : EuclideanSpace ℝ (Fin 2)}, ‖v‖ ≤ r → sMax - r ≤ maxGroundSpeed θ v sMax :=
    fun hv ↦ by linarith [(maxGroundSpeed_bounds θ (hv.trans_lt hr)).1]
  have hspd₁_lo := hspd_lo hv₁
  have hspd₂_lo := hspd_lo hv₂
  have hspd₁_pos : 0 < maxGroundSpeed θ v₁ sMax := hsr_pos.trans_le hspd₁_lo
  have hspd₂_pos : 0 < maxGroundSpeed θ v₂ sMax := hsr_pos.trans_le hspd₂_lo
  rw [show (maxGroundSpeed θ v₁ sMax)⁻¹ - (maxGroundSpeed θ v₂ sMax)⁻¹ =
      (maxGroundSpeed θ v₂ sMax - maxGroundSpeed θ v₁ sMax) /
        (maxGroundSpeed θ v₁ sMax * maxGroundSpeed θ v₂ sMax) by
      field_simp [hspd₁_pos.ne', hspd₂_pos.ne'],
    abs_div, abs_sub_comm, abs_of_pos (mul_pos hspd₁_pos hspd₂_pos)]
  exact (div_le_div₀ (by positivity) hspd_lip (sq_pos_of_pos hsr_pos)
    (by rw [sq]; exact mul_le_mul hspd₁_lo hspd₂_lo hsr_pos.le hspd₁_pos.le)).trans_eq (by ring)

/-- Carathéodory–Lipschitz regularity of
`(s, T) ↦ (maxGroundSpeed (γ.angle s) (vc (γ.curve s) T) sMax)⁻¹` along a
`Papers.arxiv_2607_03407.UnitSpeedPath`. -/
theorem isCaratheodoryLipschitzOn_inv_maxGroundSpeed
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {sMax r K : ℝ} (γ : UnitSpeedPath Ω) (hreg : IsCurrentRegularOn Ω sMax r K vc) :
    ODE.IsCaratheodoryLipschitzOn
      (fun s T ↦ (maxGroundSpeed (γ.angle s) (vc (γ.curve s) T) sMax)⁻¹)
      0 γ.len (fun _ ↦ ((1 + r / Real.sqrt (sMax ^ 2 - r ^ 2)) / (sMax - r) ^ 2) * K) := by
  have h0_mem : γ.curve 0 ∈ Ω := γ.mem_domain 0 ⟨le_rfl, γ.len_nonneg⟩
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hreg.norm_le h0_mem 0)
  have hK0 : 0 ≤ K := hreg.lipschitz_nonneg h0_mem
  have hsr_pos : 0 < sMax - r := sub_pos.mpr hreg.lt
  have hsq_pos : 0 < sMax ^ 2 - r ^ 2 := by nlinarith
  have hmeas_t : ∀ T : ℝ, AEStronglyMeasurable
      (fun s ↦ (maxGroundSpeed (γ.angle s) (vc (γ.curve s) T) sMax)⁻¹)
      (volume.restrict (Icc 0 γ.len)) := fun T ↦
    UnitSpeedPath.aestronglyMeasurable_of_continuousAt_off_finset γ.breaks
      fun s hs ↦ continuousAt_inv_maxGroundSpeed_comp γ (hreg.continuousOn T) hreg.lt
        (fun x hx ↦ hreg.norm_le hx T) hs
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨γ.len_nonneg, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall (fun _ ↦ by positivity), hmeas_t,
    (integrableOn_const (C := (sMax - r)⁻¹) (hs := measure_Icc_lt_top.ne)).mono' (hmeas_t 0) ?_,
    ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hb := inv_maxGroundSpeed_bounds (θ := γ.angle s) hreg.lt
      (hreg.norm_le (γ.mem_domain s hs) 0)
    rw [Real.norm_of_nonneg (inv_pos.mpr hb.2.1 |>.le.trans hb.2.2.1)]
    exact hb.2.2.2
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs T₁ T₂
    have hs_mem := γ.mem_domain s hs
    have h1 := abs_inv_maxGroundSpeed_sub_le (θ := γ.angle s) hreg.lt
      (hreg.norm_le hs_mem T₁) (hreg.norm_le hs_mem T₂)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (h1.trans (mul_le_mul_of_nonneg_left (hreg.lipschitz hs_mem T₁ T₂)
      (by positivity))).trans_eq (by ring)

/-- Cumulative time-dependent travel-time function `T(s)` along a
`Papers.arxiv_2607_03407.UnitSpeedPath` `γ`, defined as the global Carathéodory ODE solution of
`T'(s) = (maxGroundSpeed (γ.angle s) (vc (γ.curve s) (T s)) sMax)⁻¹` on `[0, γ.len]` with
`T(0) = 0` whenever the vector field is $L^1$-Carathéodory–Lipschitz (and `0` otherwise). -/
noncomputable def timeDepTravelFun {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (γ : UnitSpeedPath Ω) : ℝ → ℝ := by
  classical
  exact if h : ∃ k : ℝ → ℝ,
      ODE.IsCaratheodoryLipschitzOn
        (fun s T ↦ (maxGroundSpeed (γ.angle s) (vc (γ.curve s) T) sMax)⁻¹)
        0 γ.len k
    then h.choose_spec.forwardSol 0
    else fun _ ↦ 0

/-- Total time-dependent travel time `T(γ.len)` along a
`Papers.arxiv_2607_03407.UnitSpeedPath` `γ`. -/
noncomputable def timeDepTravelTime {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (γ : UnitSpeedPath Ω) : ℝ :=
  timeDepTravelFun vc sMax γ γ.len

/-- Definitional characterization of `Papers.arxiv_2607_03407.timeDepTravelTime`. -/
theorem timeDepTravelTime_def {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (γ : UnitSpeedPath Ω) :
    timeDepTravelTime vc sMax γ = timeDepTravelFun vc sMax γ γ.len := by
  rfl

/-- Initial condition `timeDepTravelFun vc sMax γ 0 = 0`. -/
@[simp, grind =]
theorem timeDepTravelFun_zero {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (γ : UnitSpeedPath Ω) : timeDepTravelFun vc sMax γ 0 = 0 := by
  classical
  rw [timeDepTravelFun]
  split_ifs with h
  · exact h.choose_spec.forwardSol_initial 0
  · rfl

/-- Total time-dependent travel time along a zero-length trivial path is `0`. -/
@[simp, grind =]
theorem timeDepTravelTime_trivial {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) :
    timeDepTravelTime vc sMax (UnitSpeedPath.trivial x hx) = 0 := by
  rw [timeDepTravelTime_def, UnitSpeedPath.trivial_len, timeDepTravelFun_zero]

end CaratheodoryTravelTime

/-! ### 3. Regularity properties, bounds, and Bellman laws -/

section RegularTimeDep

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}
  {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax r K : ℝ}

private lemma timeDepTravelFun_eq_forwardSol (γ : UnitSpeedPath Ω)
    (hreg : IsCurrentRegularOn Ω sMax r K vc) :
    ∃ (k : ℝ → ℝ) (hk : ODE.IsCaratheodoryLipschitzOn
      (fun s T ↦ (maxGroundSpeed (γ.angle s) (vc (γ.curve s) T) sMax)⁻¹) 0 γ.len k),
      timeDepTravelFun vc sMax γ = hk.forwardSol 0 := by
  classical
  have hex : ∃ k : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn
      (fun s T ↦ (maxGroundSpeed (γ.angle s) (vc (γ.curve s) T) sMax)⁻¹) 0 γ.len k :=
    ⟨_, isCaratheodoryLipschitzOn_inv_maxGroundSpeed γ hreg⟩
  refine ⟨hex.choose, hex.choose_spec, ?_⟩
  rw [timeDepTravelFun]
  split_ifs
  rfl

/-- Integral equation satisfied by `timeDepTravelFun vc sMax γ` on `[0, γ.len]`. -/
theorem timeDepTravelFun_eq_add_intervalIntegral (γ : UnitSpeedPath Ω)
    (hreg : IsCurrentRegularOn Ω sMax r K vc) : ∀ s ∈ Icc 0 γ.len,
      timeDepTravelFun vc sMax γ s = ∫ σ in (0 : ℝ)..s,
        (maxGroundSpeed (γ.angle σ) (vc (γ.curve σ) (timeDepTravelFun vc sMax γ σ)) sMax)⁻¹ := by
  obtain ⟨_, hk, hdef⟩ := timeDepTravelFun_eq_forwardSol γ hreg
  intro s hs
  simpa only [hdef, zero_add] using hk.forwardSol_eq_add_intervalIntegral 0 s hs

/-- Continuity of `timeDepTravelFun vc sMax γ` on `[0, γ.len]`. -/
theorem continuousOn_timeDepTravelFun (γ : UnitSpeedPath Ω)
    (hreg : IsCurrentRegularOn Ω sMax r K vc) :
    ContinuousOn (timeDepTravelFun vc sMax γ) (Icc 0 γ.len) := by
  obtain ⟨_, hk, hdef⟩ := timeDepTravelFun_eq_forwardSol γ hreg
  rw [hdef]
  exact hk.continuousOn_forwardSol 0

/-- Absolute continuity of `timeDepTravelFun vc sMax γ` on `[0, γ.len]`. -/
theorem absolutelyContinuousOnInterval_timeDepTravelFun (γ : UnitSpeedPath Ω)
    (hreg : IsCurrentRegularOn Ω sMax r K vc) :
    AbsolutelyContinuousOnInterval (timeDepTravelFun vc sMax γ) 0 γ.len := by
  obtain ⟨_, hk, hdef⟩ := timeDepTravelFun_eq_forwardSol γ hreg
  rw [hdef]
  exact hk.absolutelyContinuousOnInterval_forwardSol 0

/-- Almost-everywhere differential equation satisfied by `timeDepTravelFun vc sMax γ` on
`[0, γ.len]`. -/
theorem ae_hasDerivAt_timeDepTravelFun (γ : UnitSpeedPath Ω)
    (hreg : IsCurrentRegularOn Ω sMax r K vc) : ∀ᵐ s ∂volume.restrict (Icc 0 γ.len),
      HasDerivAt (timeDepTravelFun vc sMax γ) (maxGroundSpeed (γ.angle s)
        (vc (γ.curve s) (timeDepTravelFun vc sMax γ s)) sMax)⁻¹ s := by
  obtain ⟨_, hk, hdef⟩ := timeDepTravelFun_eq_forwardSol γ hreg
  rw [hdef]
  exact hk.ae_hasDerivAt_forwardSol 0

private lemma eqOn_timeDepTravelFun_of_eq_integral {g : ℝ → ℝ} (γ : UnitSpeedPath Ω)
    (hreg : IsCurrentRegularOn Ω sMax r K vc) (hg_cont : ContinuousOn g (Icc 0 γ.len))
    (hg_sol : ∀ s ∈ Icc 0 γ.len, g s = ∫ σ in (0 : ℝ)..s,
      (maxGroundSpeed (γ.angle σ) (vc (γ.curve σ) (g σ)) sMax)⁻¹) :
    EqOn g (timeDepTravelFun vc sMax γ) (Icc 0 γ.len) := by
  have hcar := isCaratheodoryLipschitzOn_inv_maxGroundSpeed γ hreg
  have h1 := hcar.eqOn_forwardSol_of_eq_add_intervalIntegral hg_cont fun s hs ↦ by
    rw [zero_add]; exact hg_sol s hs
  have h2 := hcar.eqOn_forwardSol_of_eq_add_intervalIntegral
    (continuousOn_timeDepTravelFun γ hreg)
    fun s hs ↦ by rw [zero_add]; exact timeDepTravelFun_eq_add_intervalIntegral γ hreg s hs
  intro s hs
  exact (h1 hs).trans (h2 hs).symm

/-- Two-sided uniform travel-time bounds:
`γ.len / (sMax + r) ≤ timeDepTravelTime vc sMax γ ≤ γ.len / (sMax - r)`. -/
theorem timeDepTravelTime_bounds (γ : UnitSpeedPath Ω)
    (hreg : IsCurrentRegularOn Ω sMax r K vc) :
    γ.len / (sMax + r) ≤ timeDepTravelTime vc sMax γ ∧
      timeDepTravelTime vc sMax γ ≤ γ.len / (sMax - r) := by
  have hint : IntervalIntegrable (fun σ ↦ (maxGroundSpeed (γ.angle σ)
      (vc (γ.curve σ) (timeDepTravelFun vc sMax γ σ)) sMax)⁻¹) volume 0 γ.len :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le γ.len_nonneg).mpr
      ((isCaratheodoryLipschitzOn_inv_maxGroundSpeed γ hreg).integrableOn_comp
        (continuousOn_timeDepTravelFun γ hreg))
  rw [timeDepTravelTime_def,
    timeDepTravelFun_eq_add_intervalIntegral γ hreg γ.len ⟨γ.len_nonneg, le_rfl⟩]
  exact integral_inv_maxGroundSpeed_bounds hreg.lt
    (fun s hs ↦ hreg.norm_le (γ.mem_domain s hs) _) hint

/-- Nonnegativity of `Papers.arxiv_2607_03407.timeDepTravelTime` under regularity. -/
theorem timeDepTravelTime_nonneg (γ : UnitSpeedPath Ω)
    (hreg : IsCurrentRegularOn Ω sMax r K vc) :
    0 ≤ timeDepTravelTime vc sMax γ := by
  have hr0 : 0 ≤ r :=
    (norm_nonneg _).trans (hreg.norm_le (γ.mem_domain 0 ⟨le_rfl, γ.len_nonneg⟩) 0)
  exact (div_nonneg γ.len_nonneg (by linarith [hreg.lt])).trans
    (timeDepTravelTime_bounds γ hreg).1

/-- Agreement of `timeDepTravelFun` with the time-independent cumulative travel integral when
`vc` is independent of time. -/
theorem timeDepTravelFun_eq_indepTravel
    {vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (γ : UnitSpeedPath Ω) (hvc_cont : ContinuousOn vc₀ Ω)
    (hr : r < sMax) (hvc_bound : ∀ x ∈ Ω, ‖vc₀ x‖ ≤ r) : ∀ s ∈ Icc 0 γ.len,
      timeDepTravelFun (fun x _ ↦ vc₀ x) sMax γ s =
        ∫ σ in (0 : ℝ)..s, (maxGroundSpeed (γ.angle σ) (vc₀ (γ.curve σ)) sMax)⁻¹ := by
  have hreg : IsCurrentRegularOn Ω sMax r 0 (fun x _ ↦ vc₀ x) :=
    ⟨hr, fun x hx _ ↦ hvc_bound x hx, fun _ ↦ hvc_cont, fun x _ _ _ ↦ by simp⟩
  have heq := eqOn_timeDepTravelFun_of_eq_integral γ hreg
    (continuousOn_integral_of_intervalIntegrable γ.len_nonneg
      (intervalIntegrable_inv_maxGroundSpeed_aux γ hvc_cont hr hvc_bound)) fun s _ ↦ rfl
  intro s hs
  exact (heq hs).symm

/-- Prefix property for `timeDepTravelFun` under `UnitSpeedPath.take`. -/
theorem timeDepTravelFun_take (γ : UnitSpeedPath Ω) (hreg : IsCurrentRegularOn Ω sMax r K vc)
    (t : ℝ) (ht₀ : 0 ≤ t) (htlen : t ≤ γ.len) : ∀ s ∈ Icc 0 t,
      timeDepTravelFun vc sMax (γ.take t ht₀ htlen) s = timeDepTravelFun vc sMax γ s := by
  have htlen' : (γ.take t ht₀ htlen).len ≤ γ.len := by
    rw [UnitSpeedPath.take_len]; exact htlen
  have heq := eqOn_timeDepTravelFun_of_eq_integral (γ.take t ht₀ htlen) hreg
    ((continuousOn_timeDepTravelFun γ hreg).mono (Icc_subset_Icc_right htlen'))
    fun s hs ↦ by
      rw [UnitSpeedPath.take_len] at hs
      rw [timeDepTravelFun_eq_add_intervalIntegral γ hreg s ⟨hs.1, hs.2.trans htlen⟩]
      simp only [UnitSpeedPath.take_angle, UnitSpeedPath.take_curve]
  intro s hs
  rw [← UnitSpeedPath.take_len γ t ht₀ htlen] at hs
  exact (heq hs).symm

/-- Prefix travel-time formula under `UnitSpeedPath.take`:
`timeDepTravelTime vc sMax (γ.take t ht₀ htlen) = timeDepTravelFun vc sMax γ t`. -/
theorem timeDepTravelTime_take (γ : UnitSpeedPath Ω) (hreg : IsCurrentRegularOn Ω sMax r K vc)
    (t : ℝ) (ht₀ : 0 ≤ t) (htlen : t ≤ γ.len) :
    timeDepTravelTime vc sMax (γ.take t ht₀ htlen) = timeDepTravelFun vc sMax γ t := by
  rw [timeDepTravelTime_def, UnitSpeedPath.take_len]
  exact timeDepTravelFun_take γ hreg t ht₀ htlen t ⟨ht₀, le_rfl⟩

/-- Prefix agreement of `timeDepTravelFun` on `[0, γ₁.len]` under concatenation. -/
theorem timeDepTravelFun_concat_left (γ₁ γ₂ : UnitSpeedPath Ω)
    (hjoin : γ₁.curve γ₁.len = γ₂.curve 0) (hreg : IsCurrentRegularOn Ω sMax r K vc) :
    ∀ s ∈ Icc 0 γ₁.len,
      timeDepTravelFun vc sMax (γ₁.concat γ₂ hjoin) s = timeDepTravelFun vc sMax γ₁ s := by
  let γ := γ₁.concat γ₂ hjoin
  have hγ_len : γ.len = γ₁.len + γ₂.len := UnitSpeedPath.concat_len γ₁ γ₂ hjoin
  have hle_concat : γ₁.len ≤ γ.len := by
    rw [hγ_len]; exact le_add_of_nonneg_right γ₂.len_nonneg
  have heq := eqOn_timeDepTravelFun_of_eq_integral γ₁ hreg
    ((continuousOn_timeDepTravelFun γ hreg).mono (Icc_subset_Icc_right hle_concat))
    fun s hs ↦ by
      rw [timeDepTravelFun_eq_add_intervalIntegral γ hreg s ⟨hs.1, hs.2.trans hle_concat⟩]
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le hs.1] at hσ
      have hle : σ ≤ γ₁.len := hσ.2.trans hs.2
      simp only [γ, UnitSpeedPath.concat_angle_left γ₁ γ₂ hjoin hle,
        UnitSpeedPath.concat_curve_left γ₁ γ₂ hjoin hle]
  intro s hs
  exact heq hs

/-- Time-shifted Bellman composition law on `[0, γ₂.len]` for `timeDepTravelFun` under
concatenation: starting at `t₁ := timeDepTravelTime vc sMax γ₁`, the remaining travel time along
`γ₂` solves the Carathéodory ODE for the time-shifted current `fun x t ↦ vc x (t₁ + t)`. -/
theorem timeDepTravelFun_concat_right (γ₁ γ₂ : UnitSpeedPath Ω)
    (hjoin : γ₁.curve γ₁.len = γ₂.curve 0) (hreg : IsCurrentRegularOn Ω sMax r K vc) :
    let t₁ := timeDepTravelTime vc sMax γ₁
    ∀ σ ∈ Icc 0 γ₂.len, timeDepTravelFun vc sMax (γ₁.concat γ₂ hjoin) (γ₁.len + σ) =
      t₁ + timeDepTravelFun (fun x t ↦ vc x (t₁ + t)) sMax γ₂ σ := by
  intro t₁ σ hσ
  let γ := γ₁.concat γ₂ hjoin
  have hγ_len : γ.len = γ₁.len + γ₂.len := UnitSpeedPath.concat_len γ₁ γ₂ hjoin
  let vc_shift : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x t ↦ vc x (t₁ + t)
  have hT_cont := continuousOn_timeDepTravelFun γ hreg
  have hint_all : IntervalIntegrable (fun s ↦ (maxGroundSpeed (γ.angle s)
      (vc (γ.curve s) (timeDepTravelFun vc sMax γ s)) sMax)⁻¹) volume 0 γ.len :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le γ.len_nonneg).mpr
      ((isCaratheodoryLipschitzOn_inv_maxGroundSpeed γ hreg).integrableOn_comp hT_cont)
  let U : ℝ → ℝ := fun τ ↦ timeDepTravelFun vc sMax γ (γ₁.len + τ) - t₁
  have hU_cont : ContinuousOn U (Icc 0 γ₂.len) := (hT_cont.comp
    (continuous_const.add continuous_id).continuousOn fun τ (hτ : τ ∈ Icc 0 γ₂.len) ↦ by
      change γ₁.len + τ ∈ Icc 0 γ.len
      rw [hγ_len]
      exact ⟨add_nonneg γ₁.len_nonneg hτ.1, add_le_add le_rfl hτ.2⟩).sub
    continuousOn_const
  have ht₁_eq : timeDepTravelFun vc sMax γ γ₁.len = t₁ :=
    timeDepTravelFun_concat_left γ₁ γ₂ hjoin hreg γ₁.len ⟨γ₁.len_nonneg, le_rfl⟩
  have hU_sol : ∀ τ ∈ Icc 0 γ₂.len, U τ = ∫ ρ in (0 : ℝ)..τ,
      (maxGroundSpeed (γ₂.angle ρ) (vc_shift (γ₂.curve ρ) (U ρ)) sMax)⁻¹ := fun τ hτ ↦ by
    have hmid : γ₁.len ∈ Icc 0 γ.len := by
      rw [hγ_len]; exact ⟨γ₁.len_nonneg, le_add_of_nonneg_right γ₂.len_nonneg⟩
    have hτ_mem : γ₁.len + τ ∈ Icc 0 γ.len := by
      rw [hγ_len]; exact ⟨add_nonneg γ₁.len_nonneg hτ.1, add_le_add le_rfl hτ.2⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc γ.len_nonneg hint_all (left_mem_Icc.mpr γ.len_nonneg) hmid)
      (intervalIntegrable_mono_Icc γ.len_nonneg hint_all hmid hτ_mem)
    have hU_eq : U τ = ∫ s in γ₁.len..(γ₁.len + τ), (maxGroundSpeed (γ.angle s)
        (vc (γ.curve s) (timeDepTravelFun vc sMax γ s)) sMax)⁻¹ := by
      dsimp only [U]
      rw [← ht₁_eq, timeDepTravelFun_eq_add_intervalIntegral γ hreg (γ₁.len + τ) hτ_mem,
        timeDepTravelFun_eq_add_intervalIntegral γ hreg γ₁.len hmid, ← hsplit]
      ring
    have hshift : (∫ s in γ₁.len..(γ₁.len + τ), (maxGroundSpeed (γ.angle s)
        (vc (γ.curve s) (timeDepTravelFun vc sMax γ s)) sMax)⁻¹) =
        ∫ ρ in (0 : ℝ)..τ, (maxGroundSpeed (γ.angle (γ₁.len + ρ))
          (vc (γ.curve (γ₁.len + ρ)) (timeDepTravelFun vc sMax γ (γ₁.len + ρ))) sMax)⁻¹ := by
      simpa only [add_zero] using (intervalIntegral.integral_comp_add_left (fun s ↦
        (maxGroundSpeed (γ.angle s) (vc (γ.curve s) (timeDepTravelFun vc sMax γ s)) sMax)⁻¹)
        γ₁.len (a := 0) (b := τ)).symm
    rw [hU_eq, hshift]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun ρ hρ ↦ ?_)
    rw [uIoc_of_le hτ.1] at hρ
    have hT_U : timeDepTravelFun vc sMax γ (γ₁.len + ρ) = t₁ + U ρ := by dsimp only [U]; ring
    simp only [γ, vc_shift,
      UnitSpeedPath.concat_angle_right γ₁ γ₂ hjoin (lt_add_of_pos_right γ₁.len hρ.1),
      UnitSpeedPath.concat_curve_add γ₁ γ₂ hjoin hρ.1.le, add_sub_cancel_left, hT_U]
  have heq := eqOn_timeDepTravelFun_of_eq_integral γ₂ (hreg.shift t₁) hU_cont hU_sol hσ
  dsimp only [U] at heq
  linarith

/-- Piecewise concatenation formula for `timeDepTravelFun` on `[0, γ₁.len + γ₂.len]`. -/
theorem timeDepTravelFun_concat (γ₁ γ₂ : UnitSpeedPath Ω)
    (hjoin : γ₁.curve γ₁.len = γ₂.curve 0) (hreg : IsCurrentRegularOn Ω sMax r K vc) :
    let t₁ := timeDepTravelTime vc sMax γ₁
    ∀ s ∈ Icc 0 (γ₁.len + γ₂.len),
      timeDepTravelFun vc sMax (γ₁.concat γ₂ hjoin) s =
        if s ≤ γ₁.len then timeDepTravelFun vc sMax γ₁ s
        else t₁ + timeDepTravelFun (fun x t ↦ vc x (t₁ + t)) sMax γ₂ (s - γ₁.len) := by
  intro t₁ s hs
  split_ifs with hle
  · exact timeDepTravelFun_concat_left γ₁ γ₂ hjoin hreg s ⟨hs.1, hle⟩
  · have hσ : s - γ₁.len ∈ Icc 0 γ₂.len :=
      ⟨sub_nonneg.mpr (not_le.mp hle).le, sub_le_iff_le_add'.mpr hs.2⟩
    simpa only [add_sub_cancel] using
      timeDepTravelFun_concat_right γ₁ γ₂ hjoin hreg (s - γ₁.len) hσ

/-- Total time-dependent travel time under path concatenation:
`timeDepTravelTime vc sMax (γ₁.concat γ₂ hjoin) = t₁ + timeDepTravelTime (shifted) sMax γ₂`. -/
theorem timeDepTravelTime_concat (γ₁ γ₂ : UnitSpeedPath Ω)
    (hjoin : γ₁.curve γ₁.len = γ₂.curve 0) (hreg : IsCurrentRegularOn Ω sMax r K vc) :
    let t₁ := timeDepTravelTime vc sMax γ₁
    timeDepTravelTime vc sMax (γ₁.concat γ₂ hjoin) =
      t₁ + timeDepTravelTime (fun x t ↦ vc x (t₁ + t)) sMax γ₂ := by
  intro t₁
  rw [timeDepTravelTime_def, timeDepTravelTime_def, UnitSpeedPath.concat_len]
  exact timeDepTravelFun_concat_right γ₁ γ₂ hjoin hreg γ₂.len ⟨γ₂.len_nonneg, le_rfl⟩

end RegularTimeDep

/-! ### 4. Directional segment and path-tail derivative limits -/

section DerivativeLimits

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}
  {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax r K : ℝ}

/-- Directional time-dependent travel-time derivative limit along backward straight segments
`x - δ • polarUnitVec θ ↦ x` for a varying arrival/departure shift `tδ δ → t₀`, given an explicit
segment containment witness on `Ioc 0 δ₀`. -/
theorem tendsto_timeDepTravelTime_straight_div_of_hseg
    {x : EuclideanSpace ℝ (Fin 2)} (θ : ℝ) {δ₀ : ℝ} {tδ : ℝ → ℝ} {t₀ : ℝ}
    (hreg : IsCurrentRegularOn Ω sMax r K vc) (hδ₀ : 0 < δ₀)
    (hseg : ∀ δ ∈ Ioc 0 δ₀, segment ℝ (x - δ • polarUnitVec θ) x ⊆ Ω)
    (htδ : Tendsto tδ (𝓝[>] 0) (𝓝 t₀)) :
    Tendsto (fun δ : ℝ ↦
      if h : δ ∈ Ioc 0 δ₀ then
        timeDepTravelTime (fun y τ ↦ vc y (tδ δ + τ)) sMax
          (UnitSpeedPath.straight (x - δ • polarUnitVec θ) x (hseg δ h)) / δ
      else 0) (𝓝[>] 0) (𝓝 (maxGroundSpeed θ (vc x t₀) sMax)⁻¹) := by
  have hx : x ∈ Ω := hseg δ₀ ⟨hδ₀, le_rfl⟩ (right_mem_segment ℝ _ x)
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hreg.norm_le hx 0)
  have hK0 : 0 ≤ K := hreg.lipschitz_nonneg hx
  have hsr_pos : 0 < sMax - r := sub_pos.mpr hreg.lt
  have hsq_pos : 0 < sMax ^ 2 - r ^ 2 := by nlinarith
  set C_L : ℝ := (1 + r / Real.sqrt (sMax ^ 2 - r ^ 2)) / (sMax - r) ^ 2
  have hCL0 : 0 ≤ C_L := by positivity
  set c₀ : ℝ := (maxGroundSpeed θ (vc x t₀) sMax)⁻¹
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η₁ : ℝ := ε / (4 * (C_L + 1))
  set η_t : ℝ := ε / (8 * (C_L * K + 1))
  have hη₁ : 0 < η₁ := by positivity
  have hη_t : 0 < η_t := by positivity
  obtain ⟨ρ, hρ, hcont_ρ⟩ := Metric.continuousWithinAt_iff.mp (hreg.continuousOn t₀ x hx) η₁ hη₁
  have h_ev_t : ∀ᶠ δ in 𝓝[>] 0, |tδ δ - t₀| < η_t :=
    (Metric.tendsto_nhds.mp htδ η_t hη_t).mono fun δ hδ ↦ by simpa [Real.dist_eq] using hδ
  have h_ev_δ : ∀ᶠ δ in 𝓝[>] 0,
      δ ∈ Ioc 0 (min δ₀ (min (ρ / 2) ((η_t * (sMax - r)) / 2))) :=
    Ioc_mem_nhdsGT (lt_min hδ₀ (lt_min (half_pos hρ) (half_pos (mul_pos hη_t hsr_pos))))
  filter_upwards [h_ev_δ, h_ev_t] with δ hδ htδ_close
  have hδ_pos : 0 < δ := hδ.1
  have hδ_le : δ ≤ δ₀ := hδ.2.trans (min_le_left _ _)
  have hδ_mem : δ ∈ Ioc 0 δ₀ := ⟨hδ_pos, hδ_le⟩
  have hδ_ρ : δ < ρ :=
    (hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hρ)
  have hδ_t : δ / (sMax - r) < η_t := by
    have h1 : δ < η_t * (sMax - r) :=
      (hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
        (half_lt_self (mul_pos hη_t hsr_pos))
    exact (div_lt_iff₀ hsr_pos).mpr h1
  let γ := UnitSpeedPath.straight (x - δ • polarUnitVec θ) x (hseg δ hδ_mem)
  have hdite : (if h : δ ∈ Ioc 0 δ₀ then
      timeDepTravelTime (fun y τ ↦ vc y (tδ δ + τ)) sMax
        (UnitSpeedPath.straight (x - δ • polarUnitVec θ) x (hseg δ h)) / δ
    else 0) = timeDepTravelTime (fun y τ ↦ vc y (tδ δ + τ)) sMax γ / δ := by
    split_ifs; rfl
  rw [hdite]
  let vc' : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun y τ ↦ vc y (tδ δ + τ)
  have hreg' : IsCurrentRegularOn Ω sMax r K vc' := hreg.shift (tδ δ)
  have hγ_len : γ.len = δ := UnitSpeedPath.straight_sub_smul_len x θ hδ_pos.le (hseg δ hδ_mem)
  let g : ℝ → ℝ := fun σ ↦
    (maxGroundSpeed (γ.angle σ) (vc' (γ.curve σ) (timeDepTravelFun vc' sMax γ σ)) sMax)⁻¹
  have hT_eq : timeDepTravelTime vc' sMax γ = ∫ σ in (0 : ℝ)..δ, g σ := by
    rw [timeDepTravelTime_def, hγ_len]
    simpa only [hγ_len] using
      timeDepTravelFun_eq_add_intervalIntegral γ hreg' γ.len ⟨γ.len_nonneg, le_rfl⟩
  have hg_int : IntervalIntegrable g volume 0 δ := by
    rw [← hγ_len]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le γ.len_nonneg).mpr
      ((isCaratheodoryLipschitzOn_inv_maxGroundSpeed γ hreg').integrableOn_comp
        (continuousOn_timeDepTravelFun γ hreg'))
  have hdiff_eq : timeDepTravelTime vc' sMax γ / δ - c₀ =
      (∫ σ in (0 : ℝ)..δ, (g σ - c₀)) / δ := by
    rw [hT_eq, intervalIntegral.integral_sub hg_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, sub_div,
      mul_div_cancel_left₀ _ hδ_pos.ne']
  have hpt : ∀ σ ∈ Ioc (0 : ℝ) δ, ‖g σ - c₀‖ ≤ ε / 2 := by
    intro σ hσ
    have hσ_Icc : σ ∈ Icc 0 γ.len := by rw [hγ_len]; exact Ioc_subset_Icc_self hσ
    have hy_mem : γ.curve σ ∈ Ω := γ.mem_domain σ hσ_Icc
    have hy_dist : dist (γ.curve σ) x < ρ := by
      rw [dist_eq_norm, UnitSpeedPath.straight_sub_smul_curve x θ hδ_pos (hseg δ hδ_mem) σ,
        sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hσ.2),
        norm_polarUnitVec, mul_one]
      linarith [hσ.1]
    have hvy_close : ‖vc (γ.curve σ) t₀ - vc x t₀‖ < η₁ := by
      simpa [dist_eq_norm] using hcont_ρ hy_mem hy_dist
    have hTσ_bounds : 0 ≤ timeDepTravelFun vc' sMax γ σ ∧
        timeDepTravelFun vc' sMax γ σ ≤ σ / (sMax - r) := by
      have htake := timeDepTravelTime_take γ hreg' σ hσ.1.le (hγ_len.symm ▸ hσ.2)
      have hbd := timeDepTravelTime_bounds (γ.take σ hσ.1.le (hγ_len.symm ▸ hσ.2)) hreg'
      have hnn := timeDepTravelTime_nonneg (γ.take σ hσ.1.le (hγ_len.symm ▸ hσ.2)) hreg'
      rw [htake] at hbd hnn
      rw [UnitSpeedPath.take_len] at hbd
      exact ⟨hnn, hbd.2⟩
    have hτ_close : |tδ δ + timeDepTravelFun vc' sMax γ σ - t₀| < 2 * η_t := by
      have hτ_le : timeDepTravelFun vc' sMax γ σ < η_t :=
        hTσ_bounds.2.trans_lt ((div_le_div_of_nonneg_right hσ.2 hsr_pos.le).trans_lt hδ_t)
      calc
        |tδ δ + timeDepTravelFun vc' sMax γ σ - t₀|
          = |(tδ δ - t₀) + timeDepTravelFun vc' sMax γ σ| := by ring_nf
        _ ≤ |tδ δ - t₀| + |timeDepTravelFun vc' sMax γ σ| := abs_add_le _ _
        _ = |tδ δ - t₀| + timeDepTravelFun vc' sMax γ σ := by
            rw [abs_of_nonneg hTσ_bounds.1]
        _ < η_t + η_t := add_lt_add htδ_close hτ_le
        _ = 2 * η_t := by ring
    have hvc_close : ‖vc' (γ.curve σ) (timeDepTravelFun vc' sMax γ σ) - vc x t₀‖ <
        K * (2 * η_t) + η₁ := by
      calc
        ‖vc (γ.curve σ) (tδ δ + timeDepTravelFun vc' sMax γ σ) - vc x t₀‖
          = ‖(vc (γ.curve σ) (tδ δ + timeDepTravelFun vc' sMax γ σ) - vc (γ.curve σ) t₀) +
              (vc (γ.curve σ) t₀ - vc x t₀)‖ := by abel_nf
        _ ≤ ‖vc (γ.curve σ) (tδ δ + timeDepTravelFun vc' sMax γ σ) - vc (γ.curve σ) t₀‖ +
              ‖vc (γ.curve σ) t₀ - vc x t₀‖ := norm_add_le _ _
        _ ≤ K * |tδ δ + timeDepTravelFun vc' sMax γ σ - t₀| +
              ‖vc (γ.curve σ) t₀ - vc x t₀‖ := by
            gcongr
            exact hreg.lipschitz hy_mem (tδ δ + timeDepTravelFun vc' sMax γ σ) t₀
        _ ≤ K * (2 * η_t) + ‖vc (γ.curve σ) t₀ - vc x t₀‖ := by gcongr
        _ < K * (2 * η_t) + η₁ := add_lt_add_of_le_of_lt le_rfl hvy_close
    have hang_eq : maxGroundSpeed (γ.angle σ)
        (vc' (γ.curve σ) (timeDepTravelFun vc' sMax γ σ)) sMax =
        maxGroundSpeed θ (vc' (γ.curve σ) (timeDepTravelFun vc' sMax γ σ)) sMax := by
      apply maxGroundSpeed_eq_of_polarUnitVec_eq
      rw [UnitSpeedPath.straight_angle]
      exact UnitSpeedPath.straightAngle_sub_smul_polarUnitVec x θ hδ_pos
    have hinv := abs_inv_maxGroundSpeed_sub_le (θ := θ) hreg.lt
      (hreg'.norm_le hy_mem (timeDepTravelFun vc' sMax γ σ)) (hreg.norm_le hx t₀)
    rw [Real.norm_eq_abs]
    change |g σ - c₀| ≤ ε / 2
    dsimp only [g, c₀]
    rw [hang_eq]
    calc
      |(maxGroundSpeed θ (vc' (γ.curve σ) (timeDepTravelFun vc' sMax γ σ)) sMax)⁻¹ -
          (maxGroundSpeed θ (vc x t₀) sMax)⁻¹|
        ≤ C_L * ‖vc' (γ.curve σ) (timeDepTravelFun vc' sMax γ σ) - vc x t₀‖ := hinv
      _ ≤ C_L * (K * (2 * η_t) + η₁) := mul_le_mul_of_nonneg_left hvc_close.le hCL0
      _ = 2 * (C_L * K) * η_t + C_L * η₁ := by ring
      _ ≤ 2 * (C_L * K + 1) * η_t + (C_L + 1) * η₁ := by
          gcongr <;> linarith
      _ = ε / 4 + ε / 4 := by
          have hCK_ne : C_L * K + 1 ≠ 0 := by positivity
          have hC_ne : C_L + 1 ≠ 0 := by positivity
          dsimp only [η_t, η₁]
          field_simp [hCK_ne, hC_ne]
          ring
      _ = ε / 2 := by ring
  have hnorm_int : ‖∫ σ in (0 : ℝ)..δ, (g σ - c₀)‖ ≤ δ * (ε / 2) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le hδ_pos.le
      (Eventually.of_forall hpt) (intervalIntegrable_const (μ := volume))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using hle
  rw [dist_eq_norm, hdiff_eq, Real.norm_eq_abs, abs_div, abs_of_pos hδ_pos, ← Real.norm_eq_abs]
  calc
    ‖∫ σ in (0 : ℝ)..δ, (g σ - c₀)‖ / δ
      ≤ (δ * (ε / 2)) / δ := div_le_div_of_nonneg_right hnorm_int hδ_pos.le
    _ = ε / 2 := mul_div_cancel_left₀ _ hδ_pos.ne'
    _ < ε := half_lt_self hε

/-- Directional time-dependent travel-time derivative limit along backward straight segments
`x - δ • polarUnitVec θ ↦ x` when `Ω ∈ 𝓝 x` and the time shift satisfies `tδ δ → t₀` as
`δ → 0+`. -/
theorem tendsto_timeDepTravelTime_straight_div_of_tendsto
    {x : EuclideanSpace ℝ (Fin 2)} (θ : ℝ) {tδ : ℝ → ℝ} {t₀ : ℝ}
    (hreg : IsCurrentRegularOn Ω sMax r K vc) (hΩ : Ω ∈ 𝓝 x)
    (htδ : Tendsto tδ (𝓝[>] 0) (𝓝 t₀)) :
    ∃ δ₀ > 0, ∃ hseg : ∀ δ ∈ Ioc 0 δ₀, segment ℝ (x - δ • polarUnitVec θ) x ⊆ Ω,
      Tendsto (fun δ : ℝ ↦
        if h : δ ∈ Ioc 0 δ₀ then
          timeDepTravelTime (fun y τ ↦ vc y (tδ δ + τ)) sMax
            (UnitSpeedPath.straight (x - δ • polarUnitVec θ) x (hseg δ h)) / δ
        else 0) (𝓝[>] 0) (𝓝 (maxGroundSpeed θ (vc x t₀) sMax)⁻¹) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hΩ
  refine ⟨ε / 2, half_pos hε, ?_, ?_⟩
  · intro δ hδ y hy
    apply hball
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    have hline : AffineMap.lineMap (x - δ • polarUnitVec θ) x t - x =
        (-((1 - t) * δ)) • polarUnitVec θ := by
      simp only [AffineMap.lineMap_apply_module, smul_sub, sub_smul, one_smul]
      ext i
      simp
      ring
    rw [Metric.mem_ball, dist_eq_norm, hline, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hδ.1.le), norm_polarUnitVec, mul_one]
    calc
      (1 - t) * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith [ht.1]) hδ.1.le
      _ = δ := one_mul δ
      _ ≤ ε / 2 := hδ.2
      _ < ε := half_lt_self hε
  · exact tendsto_timeDepTravelTime_straight_div_of_hseg θ hreg (half_pos hε) _ htδ

/-- Directional time-dependent travel-time derivative limit along backward straight segments
`x - δ • polarUnitVec θ ↦ x` starting from fixed time `t₀` when `Ω ∈ 𝓝 x`. -/
theorem tendsto_timeDepTravelTime_straight_div
    {x : EuclideanSpace ℝ (Fin 2)} (θ t₀ : ℝ)
    (hreg : IsCurrentRegularOn Ω sMax r K vc) (hΩ : Ω ∈ 𝓝 x) :
    ∃ δ₀ > 0, ∃ hseg : ∀ δ ∈ Ioc 0 δ₀, segment ℝ (x - δ • polarUnitVec θ) x ⊆ Ω,
      Tendsto (fun δ : ℝ ↦
        if h : δ ∈ Ioc 0 δ₀ then
          timeDepTravelTime (fun y τ ↦ vc y (t₀ + τ)) sMax
            (UnitSpeedPath.straight (x - δ • polarUnitVec θ) x (hseg δ h)) / δ
        else 0) (𝓝[>] 0) (𝓝 (maxGroundSpeed θ (vc x t₀) sMax)⁻¹) :=
  tendsto_timeDepTravelTime_straight_div_of_tendsto θ hreg hΩ tendsto_const_nhds

/-- Left path-tail derivative limit of the time-dependent travel time at `s → γ.len⁻` along any
positive-length `UnitSpeedPath` `γ` whose heading angle converges from the left to `θ_star`. -/
theorem tendsto_timeDepTravelTime_tail_div
    {θ_star : ℝ} (γ : UnitSpeedPath Ω) (hreg : IsCurrentRegularOn Ω sMax r K vc)
    (hlen : 0 < γ.len) (hθ : Tendsto γ.angle (𝓝[<] γ.len) (𝓝 θ_star)) :
    Tendsto (fun s : ℝ ↦
      if s ∈ Icc 0 γ.len then
        (timeDepTravelTime vc sMax γ - timeDepTravelFun vc sMax γ s) / (γ.len - s)
      else 0) (𝓝[<] γ.len)
      (𝓝 (maxGroundSpeed θ_star (vc (γ.curve γ.len) (timeDepTravelTime vc sMax γ)) sMax)⁻¹) := by
  let T : ℝ → ℝ := timeDepTravelFun vc sMax γ
  let Tf : ℝ := timeDepTravelTime vc sMax γ
  let φ : ℝ → ℝ := fun σ ↦ (maxGroundSpeed (γ.angle σ) (vc (γ.curve σ) (T σ)) sMax)⁻¹
  let c_star : ℝ := (maxGroundSpeed θ_star (vc (γ.curve γ.len) Tf) sMax)⁻¹
  have hT_cont := continuousOn_timeDepTravelFun γ hreg
  have hφ_int : IntervalIntegrable φ volume 0 γ.len :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le γ.len_nonneg).mpr
      ((isCaratheodoryLipschitzOn_inv_maxGroundSpeed γ hreg).integrableOn_comp hT_cont)
  have h_ev_Ico : ∀ᶠ σ in 𝓝[<] γ.len, σ ∈ Ico 0 γ.len := Ico_mem_nhdsLT hlen
  have hle_Icc : 𝓝[<] γ.len ≤ 𝓝[Icc 0 γ.len] γ.len :=
    le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset h_ev_Ico Ico_subset_Icc_self))
  have hcurve_tend : Tendsto γ.curve (𝓝[<] γ.len) (𝓝 (γ.curve γ.len)) :=
    (γ.continuousOn_curve γ.len ⟨γ.len_nonneg, le_rfl⟩).tendsto.mono_left hle_Icc
  have hT_tend : Tendsto T (𝓝[<] γ.len) (𝓝 Tf) :=
    (hT_cont γ.len ⟨γ.len_nonneg, le_rfl⟩).tendsto.mono_left hle_Icc
  have hvc_tend : Tendsto (fun σ ↦ vc (γ.curve σ) (T σ)) (𝓝[<] γ.len)
      (𝓝 (vc (γ.curve γ.len) Tf)) :=
    hreg.tendsto_vc (γ.mem_domain γ.len ⟨γ.len_nonneg, le_rfl⟩)
      (h_ev_Ico.mono fun σ hσ ↦ γ.mem_domain σ (Ico_subset_Icc_self hσ)) hcurve_tend hT_tend
  have hspd_pos : 0 < maxGroundSpeed θ_star (vc (γ.curve γ.len) Tf) sMax :=
    maxGroundSpeed_pos_of_norm_lt θ_star
      ((hreg.norm_le (γ.mem_domain γ.len ⟨γ.len_nonneg, le_rfl⟩) Tf).trans_lt hreg.lt)
  have hspd_tend : Tendsto (fun σ ↦ maxGroundSpeed (γ.angle σ) (vc (γ.curve σ) (T σ)) sMax)
      (𝓝[<] γ.len) (𝓝 (maxGroundSpeed θ_star (vc (γ.curve γ.len) Tf) sMax)) :=
    ((continuous_maxGroundSpeed sMax).continuousAt
      (x := (θ_star, vc (γ.curve γ.len) Tf))).tendsto.comp (hθ.prodMk_nhds hvc_tend)
  have hφ_tend : Tendsto φ (𝓝[<] γ.len) (𝓝 c_star) := hspd_tend.inv₀ hspd_pos.ne'
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_ev_phi : {σ : ℝ | dist (φ σ) c_star < ε / 2} ∩ Ico 0 γ.len ∈ 𝓝[<] γ.len :=
    inter_mem (Metric.tendsto_nhds.mp hφ_tend (ε / 2) (half_pos hε)) h_ev_Ico
  obtain ⟨s₀, hs₀_lt, hs₀_sub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp h_ev_phi
  filter_upwards [Ico_mem_nhdsLT hs₀_lt] with s hs_in
  have hs_Ico : s ∈ Ico 0 γ.len := (hs₀_sub hs_in).2
  have hs_Icc : s ∈ Icc 0 γ.len := Ico_subset_Icc_self hs_Ico
  have hlen_s_pos : 0 < γ.len - s := sub_pos.mpr hs_in.2
  split_ifs
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mono_Icc γ.len_nonneg hφ_int (left_mem_Icc.mpr γ.len_nonneg) hs_Icc)
    (intervalIntegrable_mono_Icc γ.len_nonneg hφ_int hs_Icc (right_mem_Icc.mpr γ.len_nonneg))
  have hdiff : Tf - T s = ∫ σ in s..γ.len, φ σ := by
    have hT_len : Tf = ∫ σ in (0 : ℝ)..γ.len, φ σ :=
      timeDepTravelFun_eq_add_intervalIntegral γ hreg γ.len ⟨γ.len_nonneg, le_rfl⟩
    have hT_s : T s = ∫ σ in (0 : ℝ)..s, φ σ :=
      timeDepTravelFun_eq_add_intervalIntegral γ hreg s hs_Icc
    linarith
  have hsub_int : (Tf - T s) / (γ.len - s) - c_star =
      (∫ σ in s..γ.len, (φ σ - c_star)) / (γ.len - s) := by
    have hφ_sub := intervalIntegrable_mono_Icc γ.len_nonneg hφ_int hs_Icc
      (right_mem_Icc.mpr γ.len_nonneg)
    rw [hdiff, intervalIntegral.integral_sub hφ_sub intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_div, mul_div_cancel_left₀ _
        hlen_s_pos.ne']
  have hne_len : ∀ᵐ σ : ℝ, σ ≠ γ.len := by simp [ae_iff, measure_singleton]
  have hpt : ∀ᵐ σ : ℝ, σ ∈ Ioc s γ.len → ‖φ σ - c_star‖ ≤ ε / 2 := by
    filter_upwards [hne_len] with σ hσ_ne hσ_mem
    have hσ_in : σ ∈ Ico s₀ γ.len := ⟨hs_in.1.trans hσ_mem.1.le, hσ_mem.2.lt_of_ne hσ_ne⟩
    simpa only [Real.norm_eq_abs, ← Real.dist_eq] using (hs₀_sub hσ_in).1.le
  have hnorm_int : ‖∫ σ in s..γ.len, (φ σ - c_star)‖ ≤ (γ.len - s) * (ε / 2) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le hs_in.2.le hpt
      (intervalIntegrable_const (μ := volume))
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hle
  rw [dist_eq_norm, hsub_int, Real.norm_eq_abs, abs_div, abs_of_pos hlen_s_pos,
    ← Real.norm_eq_abs]
  calc
    ‖∫ σ in s..γ.len, (φ σ - c_star)‖ / (γ.len - s)
      ≤ ((γ.len - s) * (ε / 2)) / (γ.len - s) :=
        div_le_div_of_nonneg_right hnorm_int hlen_s_pos.le
    _ = ε / 2 := mul_div_cancel_left₀ _ hlen_s_pos.ne'
    _ < ε := half_lt_self hε

end DerivativeLimits

end Papers.arxiv_2607_03407
