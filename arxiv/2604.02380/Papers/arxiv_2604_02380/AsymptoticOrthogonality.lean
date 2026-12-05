module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "VeloTree: Inferring single-cell trajectories from RNA velocity fields with
   varifold distances", arXiv:2604.02380 (v1), https://arxiv.org/abs/2604.02380. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2604_02380.TreeEmbedding

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Basic

/-!
# Asymptotic Orthogonality of Consecutive and Branching Edge Varifolds

This module formalizes the simultaneous small-bandwidth asymptotic regime
$\sigma_x, \sigma_t \to 0$ with $\sigma_x \asymp \sigma_t$
($k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$), proves the linear lower bound
$\|\mu_\gamma\|_{W^\ast}^2 \ge c \sigma_x$ for regular unit-speed curves, proves exponential
decay of inner products between disjoint compact curves, and proves Lemma 1 (consecutive edges
along a path) and Lemma 2 (branching edges at a common parent).

## Main declarations

- `Papers.arxiv_2604_02380.varifoldScaleFilter`: filter for $\sigma_x, \sigma_t \to 0^+$ with
  $k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$.
- `Papers.arxiv_2604_02380.varifoldInner_self_ge_linear`: self-norm lower bound $\ge c \sigma_x$.
- `Papers.arxiv_2604_02380.varifoldInner_disjoint_isLittleO`: disjoint-edge decay.
- `Papers.arxiv_2604_02380.lemma1_consecutive_edges`: Lemma 1.
- `Papers.arxiv_2604_02380.lemma2_branching_edges`: Lemma 2.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.02380v1`):
- Section 4.2:
  asymptotic orthogonality of adjacent path edges and branching edges.
- Appendix A: proofs of Lemma 1 and Lemma 2 via $\varepsilon$-subdivision
  and polynomial-exponential scale balance.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_02380

open Asymptotics Filter MeasureTheory Set
open scoped NNReal Topology

section ScaleFilter

private lemma eventually_nhdsGT_zero_iff {P : ℝ → Prop} :
    (∀ᶠ x : ℝ in 𝓝[>] 0, P x) ↔ ∃ δ > 0, ∀ x : ℝ, 0 < x → x < δ → P x := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  simp only [Set.mem_Ioi, Real.dist_eq, sub_zero]
  constructor
  · rintro ⟨δ, hδ, hP⟩
    exact ⟨δ, hδ, fun x hx0 hxd ↦ hP (by rwa [abs_of_pos hx0]) hx0⟩
  · rintro ⟨δ, hδ, hP⟩
    exact ⟨δ, hδ, fun {x} hxd hx0 ↦ hP x hx0 (by rwa [abs_of_pos hx0] at hxd)⟩

/-- Simultaneous small-bandwidth filter $\sigma_x, \sigma_t \to 0^+$ with comparable scales
$\sigma_x \asymp \sigma_t$, i.e. $k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$ (Section 4.2). -/
def varifoldScaleFilter (k₁ k₂ : ℝ) : Filter (ℝ × ℝ) :=
  (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) ⊓
    Filter.principal {p : ℝ × ℝ | k₁ * p.1 ≤ p.2 ∧ p.2 ≤ k₂ * p.1}

lemma eventually_varifoldScaleFilter_iff {k₁ k₂ : ℝ} {P : ℝ × ℝ → Prop} :
    (∀ᶠ p in varifoldScaleFilter k₁ k₂, P p) ↔
      ∃ δ > 0, ∀ σ_x σ_t : ℝ, 0 < σ_x → σ_x < δ → 0 < σ_t → σ_t < δ →
        k₁ * σ_x ≤ σ_t → σ_t ≤ k₂ * σ_x → P (σ_x, σ_t) := by
  rw [varifoldScaleFilter, Filter.eventually_inf_principal, Filter.eventually_prod_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, q, hq, hPQ⟩
    obtain ⟨δ₁, hδ₁, hp'⟩ := eventually_nhdsGT_zero_iff.mp hp
    obtain ⟨δ₂, hδ₂, hq'⟩ := eventually_nhdsGT_zero_iff.mp hq
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun σ_x σ_t hx0 hxd ht0 htd hk1 hk2 ↦ ?_⟩
    exact hPQ (hp' σ_x hx0 (lt_of_lt_of_le hxd (min_le_left _ _)))
      (hq' σ_t ht0 (lt_of_lt_of_le htd (min_le_right _ _))) ⟨hk1, hk2⟩
  · rintro ⟨δ, hδ, hP⟩
    refine ⟨fun x ↦ 0 < x ∧ x < δ,
      eventually_nhdsGT_zero_iff.mpr ⟨δ, hδ, fun _ h1 h2 ↦ ⟨h1, h2⟩⟩,
      fun y ↦ 0 < y ∧ y < δ,
      eventually_nhdsGT_zero_iff.mpr ⟨δ, hδ, fun _ h1 h2 ↦ ⟨h1, h2⟩⟩,
      fun {σ_x : ℝ} (hx : 0 < σ_x ∧ σ_x < δ) {σ_t : ℝ} (ht : 0 < σ_t ∧ σ_t < δ)
        (hk : k₁ * σ_x ≤ σ_t ∧ σ_t ≤ k₂ * σ_x) ↦
        hP σ_x σ_t hx.1 hx.2 ht.1 ht.2 hk.1 hk.2⟩

lemma varifoldScaleFilter_neBot {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (varifoldScaleFilter k₁ k₂).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hev : ∀ᶠ p in varifoldScaleFilter k₁ k₂, False := by rw [hbot]; exact Filter.eventually_bot
  rw [eventually_varifoldScaleFilter_iff] at hev
  obtain ⟨δ, hδ, hfalse⟩ := hev
  let σ_x : ℝ := min (δ / 2) (δ / (2 * k₁))
  have hx0 : 0 < σ_x := lt_min (by positivity) (by positivity)
  have hxd : σ_x < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htd : k₁ * σ_x < δ := by
    have hle : σ_x ≤ δ / (2 * k₁) := min_le_right _ _
    have hmul : k₁ * σ_x ≤ k₁ * (δ / (2 * k₁)) := mul_le_mul_of_nonneg_left hle hk₁.le
    have hcalc : k₁ * (δ / (2 * k₁)) = δ / 2 := by field_simp [hk₁.ne']
    linarith
  exact hfalse σ_x (k₁ * σ_x) hx0 hxd (mul_pos hk₁ hx0) htd le_rfl
    (mul_le_mul_of_nonneg_right hk₁₂ hx0.le)

/-- Power decay $x^r \to 0$ as $x \to 0^+$ for any $r > 0$. -/
lemma tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ x ^ r) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ r) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hr.le
  have h0 : Tendsto (fun x : ℝ ↦ x ^ r) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ r)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  rwa [Real.zero_rpow hr.ne'] at h0

/-- Polynomial-exponential decay $\sigma_x^\alpha \exp(-c \sigma_x^{-\beta}) \to 0$ as
$\sigma_x \to 0^+$ for any $\alpha \in \mathbb{R}$ and $\beta, c > 0$. -/
lemma tendsto_rpow_mul_exp_neg_rpow (α : ℝ) {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ α * Real.exp (-c * x ^ (-β))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, -α / β ≤ n := exists_nat_ge (-α / β)
  have hlim : Tendsto (fun u : ℝ ↦ u ^ n * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have hu : Tendsto (fun x : ℝ ↦ c * x ^ (-β)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hrpow : Tendsto (fun y : ℝ ↦ y ^ β) atTop atTop := tendsto_rpow_atTop hβ
    have hcomp : Tendsto (fun x : ℝ ↦ c * (x⁻¹) ^ β) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hc (hrpow.comp hinv)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le]
  have hcomp0 : Tendsto (fun x : ℝ ↦ c ^ (α / β) * ((c * x ^ (-β)) ^ n *
      Real.exp (-(c * x ^ (-β))))) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hlim.comp hu).const_mul (c ^ (α / β))
    rwa [mul_zero] at h0
  refine squeeze_zero_norm' ?_ hcomp0
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min 1 (c ^ (1 / β)))] with x hx
  have hx0 : 0 < x := hx.1
  have hxc : x < c ^ (1 / β) := lt_of_lt_of_le hx.2 (min_le_right _ _)
  let u : ℝ := c * x ^ (-β)
  have hu1 : 1 ≤ u := by
    have hpow : x ^ β < c := by
      calc
        x ^ β < (c ^ (1 / β)) ^ β := Real.rpow_lt_rpow hx0.le hxc hβ
        _ = c := by rw [← Real.rpow_mul hc.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
    have hpos : 0 < x ^ β := Real.rpow_pos_of_pos hx0 β
    dsimp [u]
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, one_le_div hpos]
    exact hpow.le
  have hrpow_id : x ^ α = c ^ (α / β) * u ^ (-α / β) := by
    dsimp [u]
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le]
    have h2 : -β * (-α / β) = α := by field_simp [hβ.ne']
    have hsum0 : α / β + -α / β = 0 := by ring
    rw [h2, ← mul_assoc, ← Real.rpow_add hc, hsum0, Real.rpow_zero, one_mul]
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    x ^ α * Real.exp (-c * x ^ (-β))
      = c ^ (α / β) * (u ^ (-α / β) * Real.exp (-u)) := by
        rw [hrpow_id]; dsimp [u]; ring_nf
    _ ≤ c ^ (α / β) * (u ^ n * Real.exp (-u)) := by
        rw [← Real.rpow_natCast u n]
        gcongr

end ScaleFilter

section IntegralHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuousOn_inner_kernel_right (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) (s : ℝ) :
    ContinuousOn (fun u ↦
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
        γ₂.speed u * γ₁.speed s) (Icc γ₂.a γ₂.b) := by
  have hk : ContinuousOn (fun u ↦
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u))
      (Icc γ₂.a γ₂.b) := by
    simp only [varifoldKernel_def]
    exact (Real.continuous_exp.comp_continuousOn
        (((continuousOn_const.sub γ₂.continuousOn).norm.pow 2).neg.div_const _)).mul
      (Real.continuous_exp.comp_continuousOn
        (((continuousOn_const.sub γ₂.continuousOn_unitTangent).norm.pow 2).neg.div_const _))
  exact (hk.mul γ₂.continuousOn_speed).mul continuousOn_const

private lemma continuousOn_inner_kernel_left (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) (u : ℝ) :
    ContinuousOn (fun s ↦
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
        γ₂.speed u * γ₁.speed s) (Icc γ₁.a γ₁.b) := by
  have hk : ContinuousOn (fun s ↦
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u))
      (Icc γ₁.a γ₁.b) := by
    simp only [varifoldKernel_def]
    exact (Real.continuous_exp.comp_continuousOn
        (((γ₁.continuousOn.sub continuousOn_const).norm.pow 2).neg.div_const _)).mul
      (Real.continuous_exp.comp_continuousOn
        (((γ₁.continuousOn_unitTangent.sub continuousOn_const).norm.pow 2).neg.div_const _))
  exact (hk.mul continuousOn_const).mul γ₁.continuousOn_speed

private lemma intervalIntegrable_inner_right (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) (s : ℝ) :
    IntervalIntegrable (fun u ↦
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
        γ₂.speed u * γ₁.speed s) volume γ₂.a γ₂.b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le γ₂.hab.le]
  exact (continuousOn_inner_kernel_right σ_x σ_t γ₁ γ₂ s).integrableOn_Icc

private lemma intervalIntegrable_outer_left (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) :
    IntervalIntegrable (fun s ↦ ∫ u in γ₂.a..γ₂.b,
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
        γ₂.speed u * γ₁.speed s) volume γ₁.a γ₁.b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le γ₁.hab.le]
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn γ₁.continuousOn_speed
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn γ₂.continuousOn_speed
  have hcont : ContinuousOn (fun s ↦ ∫ u in γ₂.a..γ₂.b,
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
        γ₂.speed u * γ₁.speed s) (Icc γ₁.a γ₁.b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrew : (Icc γ₁.a γ₁.b).domRestrict (fun s ↦ ∫ u in γ₂.a..γ₂.b,
        varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
          γ₂.speed u * γ₁.speed s) =
        fun s : Icc γ₁.a γ₁.b ↦ ∫ u in Ioc γ₂.a γ₂.b,
          varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
            γ₂.speed u * γ₁.speed s := by
      ext s; exact intervalIntegral.integral_of_le γ₂.hab.le
    rw [hrew]
    refine continuous_of_dominated (bound := fun _ ↦ max M₁ 0 * max M₂ 0) ?_ ?_
      (integrableOn_const (by simp)) ?_
    · intro s
      exact ((continuousOn_inner_kernel_right σ_x σ_t γ₁ γ₂ s).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro s
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu' : u ∈ Icc γ₂.a γ₂.b := Ioc_subset_Icc_self hu
      have hk0 := (varifoldKernel_pos σ_x σ_t (γ₁ s) (γ₁.unitTangent s)
        (γ₂ u) (γ₂.unitTangent u)).le
      have hk1 := varifoldKernel_le_one σ_x σ_t (γ₁ s) (γ₁.unitTangent s)
        (γ₂ u) (γ₂.unitTangent u)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hk0 (γ₂.speed_nonneg u))
        (γ₁.speed_nonneg s))]
      have h1 : γ₁.speed s ≤ max M₁ 0 := by
        have hb := hM₁ s s.2; rw [Real.norm_of_nonneg (γ₁.speed_nonneg _)] at hb
        exact hb.trans (le_max_left _ _)
      have h2 : γ₂.speed u ≤ max M₂ 0 := by
        have hb := hM₂ u hu'; rw [Real.norm_of_nonneg (γ₂.speed_nonneg _)] at hb
        exact hb.trans (le_max_left _ _)
      calc
        varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
            γ₂.speed u * γ₁.speed s
          ≤ 1 * γ₂.speed u * γ₁.speed s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk1 (γ₂.speed_nonneg u))
              (γ₁.speed_nonneg s)
        _ = γ₁.speed s * γ₂.speed u := by ring
        _ ≤ max M₁ 0 * max M₂ 0 :=
            mul_le_mul h1 h2 (γ₂.speed_nonneg u) (le_max_right M₁ 0)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (continuousOn_inner_kernel_left σ_x σ_t γ₁ γ₂ u).domRestrict
  exact hcont.integrableOn_Icc

/-- Upper bound on `varifoldInner` when spatial separation `‖γ₁ s - γ₂ u‖ ≥ δ ≥ 0`. -/
private lemma varifoldInner_le_of_dist_ge {σ_x σ_t δ : ℝ} (hδ : 0 ≤ δ)
    {γ₁ γ₂ : RegularCurve E}
    (hdist : ∀ s ∈ Icc γ₁.a γ₁.b, ∀ u ∈ Icc γ₂.a γ₂.b, δ ≤ ‖γ₁ s - γ₂ u‖) :
    varifoldInner σ_x σ_t γ₁ γ₂ ≤
      γ₁.arcLength * γ₂.arcLength * Real.exp (-δ ^ 2 / σ_x ^ 2) := by
  rw [varifoldInner_def]
  have hinner : ∀ s ∈ Icc γ₁.a γ₁.b,
      (∫ u in γ₂.a..γ₂.b,
        varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
          γ₂.speed u * γ₁.speed s) ≤
      (∫ u in γ₂.a..γ₂.b, γ₂.speed u) * (γ₁.speed s * Real.exp (-δ ^ 2 / σ_x ^ 2)) := by
    intro s hs
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on γ₂.hab.le
      (intervalIntegrable_inner_right σ_x σ_t γ₁ γ₂ s)
      (γ₂.intervalIntegrable_speed.mul_const _) fun u hu ↦ ?_
    rw [varifoldKernel_def]
    have hd : δ ≤ ‖γ₁ s - γ₂ u‖ := hdist s hs u hu
    have hexp1 : Real.exp (-‖γ₁ s - γ₂ u‖ ^ 2 / σ_x ^ 2) ≤ Real.exp (-δ ^ 2 / σ_x ^ 2) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (sq_le_sq.mpr (by
        rw [abs_of_nonneg hδ, abs_of_nonneg (norm_nonneg _)]; exact hd)) (sq_nonneg _)
    have hexp2 : Real.exp (-‖γ₁.unitTangent s - γ₂.unitTangent u‖ ^ 2 / σ_t ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
    have hker : Real.exp (-‖γ₁ s - γ₂ u‖ ^ 2 / σ_x ^ 2) *
        Real.exp (-‖γ₁.unitTangent s - γ₂.unitTangent u‖ ^ 2 / σ_t ^ 2) ≤
        Real.exp (-δ ^ 2 / σ_x ^ 2) := by
      nlinarith [Real.exp_pos (-‖γ₁ s - γ₂ u‖ ^ 2 / σ_x ^ 2),
        Real.exp_pos (-‖γ₁.unitTangent s - γ₂.unitTangent u‖ ^ 2 / σ_t ^ 2)]
    calc
      Real.exp (-‖γ₁ s - γ₂ u‖ ^ 2 / σ_x ^ 2) *
          Real.exp (-‖γ₁.unitTangent s - γ₂.unitTangent u‖ ^ 2 / σ_t ^ 2) *
          γ₂.speed u * γ₁.speed s
        ≤ Real.exp (-δ ^ 2 / σ_x ^ 2) * γ₂.speed u * γ₁.speed s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hker (γ₂.speed_nonneg u))
            (γ₁.speed_nonneg s)
      _ = γ₂.speed u * (γ₁.speed s * Real.exp (-δ ^ 2 / σ_x ^ 2)) := by ring
  have hint_rhs : IntervalIntegrable
      (fun s ↦ (∫ u in γ₂.a..γ₂.b, γ₂.speed u) * (γ₁.speed s * Real.exp (-δ ^ 2 / σ_x ^ 2)))
      volume γ₁.a γ₁.b :=
    (γ₁.intervalIntegrable_speed.mul_const _).const_mul _
  calc
    (∫ s in γ₁.a..γ₁.b, ∫ u in γ₂.a..γ₂.b,
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
        γ₂.speed u * γ₁.speed s)
      ≤ ∫ s in γ₁.a..γ₁.b,
          (∫ u in γ₂.a..γ₂.b, γ₂.speed u) * (γ₁.speed s * Real.exp (-δ ^ 2 / σ_x ^ 2)) :=
        intervalIntegral.integral_mono_on γ₁.hab.le
          (intervalIntegrable_outer_left σ_x σ_t γ₁ γ₂) hint_rhs fun s hs ↦ hinner s hs
    _ = (∫ u in γ₂.a..γ₂.b, γ₂.speed u) *
          ((∫ s in γ₁.a..γ₁.b, γ₁.speed s) * Real.exp (-δ ^ 2 / σ_x ^ 2)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    _ = γ₁.arcLength * γ₂.arcLength * Real.exp (-δ ^ 2 / σ_x ^ 2) := by
        rw [← RegularCurve.arcLength_def, ← RegularCurve.arcLength_def]; ring

/-- Upper bound on `varifoldInner` when tangent separation `‖t₁ s - t₂ u‖ ≥ δ ≥ 0`. -/
private lemma varifoldInner_le_of_tangent_dist_ge {σ_x σ_t δ : ℝ} (hδ : 0 ≤ δ)
    {γ₁ γ₂ : RegularCurve E}
    (htdist : ∀ s ∈ Icc γ₁.a γ₁.b, ∀ u ∈ Icc γ₂.a γ₂.b,
      δ ≤ ‖γ₁.unitTangent s - γ₂.unitTangent u‖) :
    varifoldInner σ_x σ_t γ₁ γ₂ ≤
      γ₁.arcLength * γ₂.arcLength * Real.exp (-δ ^ 2 / σ_t ^ 2) := by
  rw [varifoldInner_def]
  have hinner : ∀ s ∈ Icc γ₁.a γ₁.b,
      (∫ u in γ₂.a..γ₂.b,
        varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
          γ₂.speed u * γ₁.speed s) ≤
      (∫ u in γ₂.a..γ₂.b, γ₂.speed u) * (γ₁.speed s * Real.exp (-δ ^ 2 / σ_t ^ 2)) := by
    intro s hs
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on γ₂.hab.le
      (intervalIntegrable_inner_right σ_x σ_t γ₁ γ₂ s)
      (γ₂.intervalIntegrable_speed.mul_const _) fun u hu ↦ ?_
    rw [varifoldKernel_def]
    have hd : δ ≤ ‖γ₁.unitTangent s - γ₂.unitTangent u‖ := htdist s hs u hu
    have hexp1 : Real.exp (-‖γ₁ s - γ₂ u‖ ^ 2 / σ_x ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
    have hexp2 : Real.exp (-‖γ₁.unitTangent s - γ₂.unitTangent u‖ ^ 2 / σ_t ^ 2) ≤
        Real.exp (-δ ^ 2 / σ_t ^ 2) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (sq_le_sq.mpr (by
        rw [abs_of_nonneg hδ, abs_of_nonneg (norm_nonneg _)]; exact hd)) (sq_nonneg _)
    have hker : Real.exp (-‖γ₁ s - γ₂ u‖ ^ 2 / σ_x ^ 2) *
        Real.exp (-‖γ₁.unitTangent s - γ₂.unitTangent u‖ ^ 2 / σ_t ^ 2) ≤
        Real.exp (-δ ^ 2 / σ_t ^ 2) := by
      nlinarith [Real.exp_pos (-‖γ₁ s - γ₂ u‖ ^ 2 / σ_x ^ 2),
        Real.exp_pos (-‖γ₁.unitTangent s - γ₂.unitTangent u‖ ^ 2 / σ_t ^ 2)]
    calc
      Real.exp (-‖γ₁ s - γ₂ u‖ ^ 2 / σ_x ^ 2) *
          Real.exp (-‖γ₁.unitTangent s - γ₂.unitTangent u‖ ^ 2 / σ_t ^ 2) *
          γ₂.speed u * γ₁.speed s
        ≤ Real.exp (-δ ^ 2 / σ_t ^ 2) * γ₂.speed u * γ₁.speed s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hker (γ₂.speed_nonneg u))
            (γ₁.speed_nonneg s)
      _ = γ₂.speed u * (γ₁.speed s * Real.exp (-δ ^ 2 / σ_t ^ 2)) := by ring
  have hint_rhs : IntervalIntegrable
      (fun s ↦ (∫ u in γ₂.a..γ₂.b, γ₂.speed u) * (γ₁.speed s * Real.exp (-δ ^ 2 / σ_t ^ 2)))
      volume γ₁.a γ₁.b :=
    (γ₁.intervalIntegrable_speed.mul_const _).const_mul _
  calc
    (∫ s in γ₁.a..γ₁.b, ∫ u in γ₂.a..γ₂.b,
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
        γ₂.speed u * γ₁.speed s)
      ≤ ∫ s in γ₁.a..γ₁.b,
          (∫ u in γ₂.a..γ₂.b, γ₂.speed u) * (γ₁.speed s * Real.exp (-δ ^ 2 / σ_t ^ 2)) :=
        intervalIntegral.integral_mono_on γ₁.hab.le
          (intervalIntegrable_outer_left σ_x σ_t γ₁ γ₂) hint_rhs fun s hs ↦ hinner s hs
    _ = (∫ u in γ₂.a..γ₂.b, γ₂.speed u) *
          ((∫ s in γ₁.a..γ₁.b, γ₁.speed s) * Real.exp (-δ ^ 2 / σ_t ^ 2)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    _ = γ₁.arcLength * γ₂.arcLength * Real.exp (-δ ^ 2 / σ_t ^ 2) := by
        rw [← RegularCurve.arcLength_def, ← RegularCurve.arcLength_def]; ring

/-- Four-block bilinearity of `varifoldInner` under subdividing `γ₁` at `c₁` and `γ₂` at `c₂`. -/
private lemma varifoldInner_four_blocks (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E)
    {c₁ c₂ : ℝ} (hc₁a : γ₁.a < c₁) (hc₁b : c₁ < γ₁.b) (hc₂a : γ₂.a < c₂) (hc₂b : c₂ < γ₂.b) :
    varifoldInner σ_x σ_t γ₁ γ₂ =
      varifoldInner σ_x σ_t
        (γ₁.subcurve le_rfl hc₁a hc₁b.le) (γ₂.subcurve le_rfl hc₂a hc₂b.le) +
      varifoldInner σ_x σ_t
        (γ₁.subcurve le_rfl hc₁a hc₁b.le) (γ₂.subcurve hc₂a.le hc₂b le_rfl) +
      varifoldInner σ_x σ_t
        (γ₁.subcurve hc₁a.le hc₁b le_rfl) (γ₂.subcurve le_rfl hc₂a hc₂b.le) +
      varifoldInner σ_x σ_t
        (γ₁.subcurve hc₁a.le hc₁b le_rfl) (γ₂.subcurve hc₂a.le hc₂b le_rfl) := by
  rw [← varifoldInner_subcurve_add_left σ_x σ_t γ₁ γ₂ hc₁a hc₁b,
    ← varifoldInner_subcurve_add_right σ_x σ_t (γ₁.subcurve le_rfl hc₁a hc₁b.le) γ₂ hc₂a hc₂b,
    ← varifoldInner_subcurve_add_right σ_x σ_t (γ₁.subcurve hc₁a.le hc₁b le_rfl) γ₂ hc₂a hc₂b]
  ring

end IntegralHelpers

section SelfNormAndDisjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Self-norm linear lower bound** (Appendix A, lines 691--699): for a unit-speed regular
curve $\gamma : [0, L] \to E$, $\|\mu_\gamma\|_{W^\ast}^2 \ge c \sigma_x$ for all sufficiently
small $\sigma_x, \sigma_t$ with $k_1 \sigma_x \le \sigma_t$. -/
theorem varifoldInner_self_ge_linear {γ : RegularCurve E} (hγ : γ.IsUnitSpeed)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (_hk₁₂ : k₁ ≤ k₂) :
    ∃ c > 0, ∀ᶠ p in varifoldScaleFilter k₁ k₂,
      c * p.1 ≤ varifoldInner p.1 p.2 γ γ := by
  obtain ⟨K, hK⟩ := γ.exists_lipschitzOnWith_unitTangent
  have hb_pos : 0 < γ.b := hγ.1 ▸ γ.hab
  let c : ℝ := γ.b * Real.exp (-1 - (K : ℝ) ^ 2 / k₁ ^ 2)
  refine ⟨c, by positivity, ?_⟩
  rw [eventually_varifoldScaleFilter_iff]
  refine ⟨γ.b, hb_pos, fun σ_x σ_t hx0 hxb ht0 _ hk1 _ ↦ ?_⟩
  rw [varifoldInner_def, hγ.1]
  have hker_lb : ∀ s ∈ Icc (0 : ℝ) γ.b, ∀ u ∈ Icc (0 : ℝ) γ.b, |s - u| ≤ σ_x →
      Real.exp (-1 - (K : ℝ) ^ 2 / k₁ ^ 2) ≤
        varifoldKernel σ_x σ_t (γ s) (γ.unitTangent s) (γ u) (γ.unitTangent u) := by
    intro s hs u hu hsu
    rw [varifoldKernel_def]
    have hx_dist : ‖γ s - γ u‖ ≤ σ_x := (hγ.dist_le hs hu).trans hsu
    have ht_dist : ‖γ.unitTangent s - γ.unitTangent u‖ ≤ (K : ℝ) * σ_x := by
      have hd := hK.dist_le_mul s (hγ.1 ▸ hs) u (hγ.1 ▸ hu)
      rw [dist_eq_norm, Real.dist_eq] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left hsu K.coe_nonneg)
    have h1 : -1 ≤ -‖γ s - γ u‖ ^ 2 / σ_x ^ 2 := by
      rw [neg_div, neg_le_neg_iff, div_le_one (sq_pos_of_pos hx0)]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hx0])
    have h2 : -(K : ℝ) ^ 2 / k₁ ^ 2 ≤ -‖γ.unitTangent s - γ.unitTangent u‖ ^ 2 / σ_t ^ 2 := by
      rw [neg_div, neg_div, neg_le_neg_iff,
        div_le_div_iff₀ (sq_pos_of_pos ht0) (sq_pos_of_pos hk₁)]
      have hsq1 : ‖γ.unitTangent s - γ.unitTangent u‖ ^ 2 ≤ ((K : ℝ) * σ_x) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact ht_dist)
      have hsq2 : (k₁ * σ_x) ^ 2 ≤ σ_t ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity), abs_of_pos ht0]; exact hk1)
      nlinarith [sq_nonneg (K : ℝ), sq_nonneg σ_x]
    calc
      Real.exp (-1 - (K : ℝ) ^ 2 / k₁ ^ 2)
        = Real.exp (-1) * Real.exp (-(K : ℝ) ^ 2 / k₁ ^ 2) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-‖γ s - γ u‖ ^ 2 / σ_x ^ 2) *
            Real.exp (-‖γ.unitTangent s - γ.unitTangent u‖ ^ 2 / σ_t ^ 2) :=
          mul_le_mul (Real.exp_le_exp.mpr h1) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le
            (Real.exp_pos _).le
  have hinner_lb : ∀ s ∈ Icc (0 : ℝ) γ.b,
      σ_x * Real.exp (-1 - (K : ℝ) ^ 2 / k₁ ^ 2) ≤
        ∫ u in (0 : ℝ)..γ.b,
          varifoldKernel σ_x σ_t (γ s) (γ.unitTangent s) (γ u) (γ.unitTangent u) *
            γ.speed u * γ.speed s := by
    intro s hs
    let a_s : ℝ := max 0 (s - σ_x)
    let b_s : ℝ := min γ.b (s + σ_x)
    have ha0 : 0 ≤ a_s := le_max_left _ _
    have hab_s : a_s ≤ b_s := by
      dsimp only [a_s, b_s]
      rw [max_le_iff]
      exact ⟨le_min hb_pos.le (by linarith [hs.1]), le_min (by linarith [hs.2]) (by linarith)⟩
    have hbL : b_s ≤ γ.b := min_le_left _ _
    have hlen : σ_x ≤ b_s - a_s := by
      by_cases htop : s + σ_x ≤ γ.b
      · have hb_eq : b_s = s + σ_x := min_eq_right htop
        have ha_le : a_s ≤ s := max_le hs.1 (by linarith)
        linarith
      · push Not at htop
        have hb_eq : b_s = γ.b := min_eq_left htop.le
        by_cases hs_lo : s - σ_x ≤ 0
        · have ha_eq : a_s = 0 := max_eq_left hs_lo
          linarith
        · push Not at hs_lo
          have ha_eq : a_s = s - σ_x := max_eq_right hs_lo.le
          linarith [hs.2]
    let g : ℝ → ℝ := fun u ↦
      varifoldKernel σ_x σ_t (γ s) (γ.unitTangent s) (γ u) (γ.unitTangent u) *
        γ.speed u * γ.speed s
    have hg_nonneg : ∀ u : ℝ, 0 ≤ g u := fun u ↦
      mul_nonneg (mul_nonneg (varifoldKernel_pos _ _ _ _ _ _).le (γ.speed_nonneg u))
        (γ.speed_nonneg s)
    have hg_int : IntervalIntegrable g volume 0 γ.b := by
      have h0a : (0 : ℝ) = γ.a := hγ.1.symm
      rw [h0a]
      exact intervalIntegrable_inner_right σ_x σ_t γ γ s
    have hsplit1 : (∫ u in (0 : ℝ)..a_s, g u) + (∫ u in a_s..γ.b, g u) = ∫ u in (0 : ℝ)..γ.b, g u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le ha0 (hab_s.trans hbL))))
        (hg_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le ha0 (hab_s.trans hbL))))
    have hsplit2 : (∫ u in a_s..b_s, g u) + (∫ u in b_s..γ.b, g u) = ∫ u in a_s..γ.b, g u :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hg_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le ha0 (hab_s.trans hbL)))).mono_set
          (uIcc_subset_uIcc_left (mem_uIcc_of_le hab_s hbL)))
        ((hg_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le ha0 (hab_s.trans hbL)))).mono_set
          (uIcc_subset_uIcc_right (mem_uIcc_of_le hab_s hbL)))
    have hnonneg1 : 0 ≤ ∫ u in (0 : ℝ)..a_s, g u :=
      intervalIntegral.integral_nonneg ha0 fun u _ ↦ hg_nonneg u
    have hnonneg3 : 0 ≤ ∫ u in b_s..γ.b, g u :=
      intervalIntegral.integral_nonneg hbL fun u _ ↦ hg_nonneg u
    have hmid : (b_s - a_s) * Real.exp (-1 - (K : ℝ) ^ 2 / k₁ ^ 2) ≤ ∫ u in a_s..b_s, g u := by
      have hconst : ∫ _ in a_s..b_s, Real.exp (-1 - (K : ℝ) ^ 2 / k₁ ^ 2) =
          (b_s - a_s) * Real.exp (-1 - (K : ℝ) ^ 2 / k₁ ^ 2) := by simp
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hab_s intervalIntegrable_const
        ((hg_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le ha0 (hab_s.trans hbL)))).mono_set
          (uIcc_subset_uIcc_left (mem_uIcc_of_le hab_s hbL))) fun u hu ↦ ?_
      have huL : u ∈ Icc (0 : ℝ) γ.b := ⟨ha0.trans hu.1, hu.2.trans hbL⟩
      have hsu : |s - u| ≤ σ_x := by
        rw [abs_sub_le_iff]
        have ha_ge : s - σ_x ≤ a_s := le_max_right _ _
        have hb_le : b_s ≤ s + σ_x := min_le_right _ _
        constructor <;> linarith [hu.1, hu.2]
      dsimp only [g]
      rw [hγ.2 u huL, hγ.2 s hs, mul_one, mul_one]
      exact hker_lb s hs u huL hsu
    calc
      σ_x * Real.exp (-1 - (K : ℝ) ^ 2 / k₁ ^ 2)
        ≤ (b_s - a_s) * Real.exp (-1 - (K : ℝ) ^ 2 / k₁ ^ 2) :=
          mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le
      _ ≤ ∫ u in a_s..b_s, g u := hmid
      _ ≤ ∫ u in (0 : ℝ)..γ.b, g u := by linarith
  have hout_const : ∫ _ in (0 : ℝ)..γ.b, (σ_x * Real.exp (-1 - (K : ℝ) ^ 2 / k₁ ^ 2)) =
      c * σ_x := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, c]; ring
  rw [← hout_const]
  refine intervalIntegral.integral_mono_on hb_pos.le intervalIntegrable_const
    ?_ fun s hs ↦ hinner_lb s hs
  have h0a : (0 : ℝ) = γ.a := hγ.1.symm
  rw [h0a]
  exact intervalIntegrable_outer_left σ_x σ_t γ γ

/-- **Exponential decay for disjoint compact curves**: if two unit-speed regular curves have
disjoint compact images, their varifold inner product is negligible relative to the sum of their
self-norms as $\sigma_x, \sigma_t \to 0$ with $\sigma_x \asymp \sigma_t$. -/
theorem varifoldInner_disjoint_isLittleO {γ₁ γ₂ : RegularCurve E}
    (hγ₁ : γ₁.IsUnitSpeed) (hγ₂ : γ₂.IsUnitSpeed)
    (hdisj : Disjoint (γ₁ '' Icc 0 γ₁.b) (γ₂ '' Icc 0 γ₂.b))
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦ varifoldInner p.1 p.2 γ₁ γ₂) =o[varifoldScaleFilter k₁ k₂]
      (fun p : ℝ × ℝ ↦ varifoldInner p.1 p.2 γ₁ γ₁ + varifoldInner p.1 p.2 γ₂ γ₂) := by
  have hb₁ : 0 < γ₁.b := hγ₁.1 ▸ γ₁.hab
  have hb₂ : 0 < γ₂.b := hγ₂.1 ▸ γ₂.hab
  have hcomp : IsCompact (Icc (0 : ℝ) γ₁.b ×ˢ Icc (0 : ℝ) γ₂.b) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) γ₁.b ×ˢ Icc (0 : ℝ) γ₂.b).Nonempty :=
    (nonempty_Icc.mpr hb₁.le).prod (nonempty_Icc.mpr hb₂.le)
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ ‖γ₁ q.1 - γ₂ q.2‖)
      (Icc (0 : ℝ) γ₁.b ×ˢ Icc (0 : ℝ) γ₂.b) :=
    ((γ₁.continuousOn.comp continuousOn_fst (fun _ h ↦ hγ₁.1 ▸ (mem_prod.mp h).1)).sub
      (γ₂.continuousOn.comp continuousOn_snd (fun _ h ↦ hγ₂.1 ▸ (mem_prod.mp h).2))).norm
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hcomp.exists_isMinOn hne hcont
  let δ : ℝ := ‖γ₁ q₀.1 - γ₂ q₀.2‖
  have hδ_pos : 0 < δ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    exact Set.disjoint_left.mp hdisj
      ⟨q₀.1, (mem_prod.mp hq₀_mem).1, rfl⟩
      ⟨q₀.2, (mem_prod.mp hq₀_mem).2, heq.symm⟩
  obtain ⟨c₁, hc₁, hlb₁⟩ := varifoldInner_self_ge_linear hγ₁ hk₁ hk₁₂
  obtain ⟨c₂, hc₂, hlb₂⟩ := varifoldInner_self_ge_linear hγ₂ hk₁ hk₁₂
  rw [isLittleO_iff]
  intro ε hε
  have hlim : Tendsto (fun x : ℝ ↦ (γ₁.b * γ₂.b / (c₁ + c₂)) * x ^ (-1 : ℝ) *
      Real.exp (-δ ^ 2 * x ^ (-2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_rpow (-1 : ℝ) (by norm_num : (0 : ℝ) < 2)
      (sq_pos_of_pos hδ_pos)).const_mul (γ₁.b * γ₂.b / (c₁ + c₂))
    simpa only [mul_zero, mul_assoc] using h0
  have hev_x : ∀ᶠ x : ℝ in 𝓝[>] 0,
      (γ₁.b * γ₂.b / (c₁ + c₂)) * x ^ (-1 : ℝ) * Real.exp (-δ ^ 2 * x ^ (-2 : ℝ)) ≤ ε :=
    (hlim.eventually (ge_mem_nhds hε)).mono fun _ h ↦ h
  have hev_prod : ∀ᶠ p : ℝ × ℝ in varifoldScaleFilter k₁ k₂,
      0 < p.1 ∧
      (γ₁.b * γ₂.b / (c₁ + c₂)) * p.1 ^ (-1 : ℝ) * Real.exp (-δ ^ 2 * p.1 ^ (-2 : ℝ)) ≤ ε := by
    rw [varifoldScaleFilter, Filter.eventually_inf_principal]
    exact ((Filter.Eventually.and self_mem_nhdsWithin hev_x).prod_inl (𝓝[>] (0 : ℝ))).mono
      fun p hp _ ↦ hp
  filter_upwards [hlb₁, hlb₂, hev_prod] with p h1 h2 ⟨hx0, hbound⟩
  have hub : varifoldInner p.1 p.2 γ₁ γ₂ ≤ γ₁.b * γ₂.b * Real.exp (-δ ^ 2 / p.1 ^ 2) := by
    have hle := varifoldInner_le_of_dist_ge (σ_x := p.1) (σ_t := p.2) (δ := δ) hδ_pos.le
      (γ₁ := γ₁) (γ₂ := γ₂) fun s hs u hu ↦ by
        have hmem : (s, u) ∈ Icc (0 : ℝ) γ₁.b ×ˢ Icc (0 : ℝ) γ₂.b :=
          mem_prod.mpr ⟨by rwa [← hγ₁.1], by rwa [← hγ₂.1]⟩
        exact hq₀_min hmem
    rwa [hγ₁.arcLength_eq, hγ₂.arcLength_eq] at hle
  have hden_lb : (c₁ + c₂) * p.1 ≤
      ‖varifoldInner p.1 p.2 γ₁ γ₁ + varifoldInner p.1 p.2 γ₂ γ₂‖ := by
    rw [Real.norm_of_nonneg (add_nonneg (varifoldInner_nonneg _ _ _ _)
      (varifoldInner_nonneg _ _ _ _))]
    linarith
  rw [Real.norm_of_nonneg (varifoldInner_nonneg _ _ _ _)]
  have hexp_rew : Real.exp (-δ ^ 2 / p.1 ^ 2) = Real.exp (-δ ^ 2 * p.1 ^ (-2 : ℝ)) := by
    congr 1
    rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_eq_mul_inv]
  have hden_pos : 0 < (c₁ + c₂) * p.1 := by positivity
  calc
    varifoldInner p.1 p.2 γ₁ γ₂
      ≤ γ₁.b * γ₂.b * Real.exp (-δ ^ 2 * p.1 ^ (-2 : ℝ)) := hexp_rew ▸ hub
    _ = ((γ₁.b * γ₂.b / (c₁ + c₂)) * p.1 ^ (-1 : ℝ) *
          Real.exp (-δ ^ 2 * p.1 ^ (-2 : ℝ))) * ((c₁ + c₂) * p.1) := by
        rw [Real.rpow_neg_one]
        field_simp [(add_pos hc₁ hc₂).ne', hx0.ne']
    _ ≤ ε * ‖varifoldInner p.1 p.2 γ₁ γ₁ + varifoldInner p.1 p.2 γ₂ γ₂‖ :=
        mul_le_mul hbound hden_lb hden_pos.le hε.le

end SelfNormAndDisjoint

section EdgeOrthogonality

/-- **Lemma 1** (, Eq. 9 ): for consecutive parent-child edges
$i < j < k$ under Assumption 1,
$\langle \mu_{\gamma_{x_i, x_j}}, \mu_{\gamma_{x_j, x_k}} \rangle_{W^\ast}
= o\left(\|\mu_{\gamma_{x_i, x_j}}\|_{W^\ast}^2 + \|\mu_{\gamma_{x_j, x_k}}\|_{W^\ast}^2\right)$
as $\sigma_x, \sigma_t \to 0$ with $\sigma_x \asymp \sigma_t$. -/
theorem lemma1_consecutive_edges {V : Type*} {d : ℕ} (ETree : EmbeddedRootedTree V d)
    (hA1 : ETree.SatisfiesAssumption1) {i j k : V}
    (h₁ : ETree.hT.IsChild ETree.r i j) (h₂ : ETree.hT.IsChild ETree.r j k)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦ varifoldInner p.1 p.2 (ETree.edgeCurve h₁) (ETree.edgeCurve h₂))
      =o[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦
      varifoldInner p.1 p.2 (ETree.edgeCurve h₁) (ETree.edgeCurve h₁) +
      varifoldInner p.1 p.2 (ETree.edgeCurve h₂) (ETree.edgeCurve h₂)) := by
  let γ₁ := ETree.edgeCurve h₁
  let γ₂ := ETree.edgeCurve h₂
  have u₁ : γ₁.IsUnitSpeed := ETree.edgeUnitSpeed h₁
  have u₂ : γ₂.IsUnitSpeed := ETree.edgeUnitSpeed h₂
  have hb₁ : 0 < γ₁.b := u₁.1 ▸ γ₁.hab
  have hb₂ : 0 < γ₂.b := u₂.1 ▸ γ₂.hab
  have hjoin : γ₁ γ₁.b = γ₂ 0 := by
    dsimp [γ₁, γ₂]
    rw [← RegularCurve.endPt_def, ← u₂.1, ← RegularCurve.startPt_def]
    exact (ETree.edgeEnd h₁).trans (ETree.edgeStart h₂).symm
  obtain ⟨r₁, hr₁, hchord₁⟩ := u₁.exists_chord_ge (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨r₂, hr₂, hchord₂⟩ := u₂.exists_chord_ge (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨c₁, hc₁, hlb₁⟩ := varifoldInner_self_ge_linear u₁ hk₁ hk₁₂
  obtain ⟨c₂, hc₂, hlb₂⟩ := varifoldInner_self_ge_linear u₂ hk₁ hk₁₂
  let r₀ : ℝ := min (min (γ₁.b / 2) (γ₂.b / 2)) (min r₁ r₂)
  have hr₀ : 0 < r₀ := lt_min (lt_min (by positivity) (by positivity)) (lt_min hr₁ hr₂)
  let csum : ℝ := c₁ + c₂
  have hcsum : 0 < csum := add_pos hc₁ hc₂
  have hlim_tot : Tendsto (fun x : ℝ ↦
      (1 / csum) * x ^ (1 / 2 : ℝ) +
      ((γ₁.b + γ₂.b) / csum) * x ^ (-1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ (-1 / 2 : ℝ)) +
      (γ₁.b * γ₂.b / csum) * x ^ (-1 : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ (-1 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℝ ↦ (1 / csum) * x ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (1 / csum)
      rwa [mul_zero] at h0
    have ht2 : Tendsto (fun x : ℝ ↦ ((γ₁.b + γ₂.b) / csum) * x ^ (-1 / 4 : ℝ) *
        Real.exp (-(1 / 4 : ℝ) * x ^ (-1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (tendsto_rpow_mul_exp_neg_rpow (-1 / 4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 4)).const_mul ((γ₁.b + γ₂.b) / csum)
      rw [mul_zero] at h0
      convert h0 using 1
      ext x; simp only [neg_div]; ring
    have ht3 : Tendsto (fun x : ℝ ↦ (γ₁.b * γ₂.b / csum) * x ^ (-1 : ℝ) *
        Real.exp (-(1 / 4 : ℝ) * x ^ (-1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (tendsto_rpow_mul_exp_neg_rpow (-1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (γ₁.b * γ₂.b / csum)
      rw [mul_zero] at h0
      convert h0 using 1
      ext x; simp only [neg_div]; ring
    simpa only [add_zero] using (ht1.add ht2).add ht3
  rw [isLittleO_iff]
  intro η hη
  have hev_x : ∀ᶠ x : ℝ in 𝓝[>] 0,
      0 < x ∧ x ^ (3 / 4 : ℝ) < r₀ ∧
      (1 / csum) * x ^ (1 / 2 : ℝ) +
      ((γ₁.b + γ₂.b) / csum) * x ^ (-1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ (-1 / 2 : ℝ)) +
      (γ₁.b * γ₂.b / csum) * x ^ (-1 : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ (-1 / 2 : ℝ)) ≤ η := by
    have hr_lim := tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 3 / 4)
    exact Filter.Eventually.and self_mem_nhdsWithin
      ((hr_lim.eventually (gt_mem_nhds hr₀)).and (hlim_tot.eventually (ge_mem_nhds hη)))
  have hev_prod : ∀ᶠ p : ℝ × ℝ in varifoldScaleFilter k₁ k₂,
      0 < p.1 ∧ p.1 ^ (3 / 4 : ℝ) < r₀ ∧
      (1 / csum) * p.1 ^ (1 / 2 : ℝ) +
      ((γ₁.b + γ₂.b) / csum) * p.1 ^ (-1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * p.1 ^ (-1 / 2 : ℝ)) +
      (γ₁.b * γ₂.b / csum) * p.1 ^ (-1 : ℝ) * Real.exp (-(1 / 4 : ℝ) * p.1 ^ (-1 / 2 : ℝ)) ≤ η := by
    rw [varifoldScaleFilter, Filter.eventually_inf_principal]
    exact (hev_x.prod_inl (𝓝[>] (0 : ℝ))).mono fun p hp _ ↦ hp
  filter_upwards [hlb₁, hlb₂, hev_prod] with p h1 h2 ⟨hx0, hε_r₀, hbound⟩
  let ε : ℝ := p.1 ^ (3 / 4 : ℝ)
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hx0 _
  have hε_b₁ : ε < γ₁.b := lt_of_lt_of_le (lt_of_lt_of_le hε_r₀ (min_le_left _ _))
    ((min_le_left _ _).trans (by linarith))
  have hε_b₂ : ε < γ₂.b := lt_of_lt_of_le (lt_of_lt_of_le hε_r₀ (min_le_left _ _))
    ((min_le_right _ _).trans (by linarith))
  have hε_r₁ : ε ≤ r₁ := (lt_of_lt_of_le hε_r₀ (min_le_right _ _)).le.trans (min_le_left _ _)
  have hε_r₂ : ε ≤ r₂ := (lt_of_lt_of_le hε_r₀ (min_le_right _ _)).le.trans (min_le_right _ _)
  have hc₁a : γ₁.a < γ₁.b - ε := by rw [u₁.1]; linarith
  have hc₁b : γ₁.b - ε < γ₁.b := by linarith
  have hc₂a : γ₂.a < ε := by rw [u₂.1]; exact hε0
  have hchord_left : (1 / 2 : ℝ) * ε ≤ ‖γ₁ (γ₁.b - ε) - γ₂ 0‖ := by
    rw [← hjoin]
    have hch := hchord₁ (γ₁.b - ε) ⟨by linarith, by linarith⟩ γ₁.b ⟨hb₁.le, le_rfl⟩
      (by rw [show γ₁.b - (γ₁.b - ε) = ε by ring, abs_of_pos hε0]; exact hε_r₁)
    rw [show γ₁.b - (γ₁.b - ε) = ε by ring, abs_of_pos hε0] at hch
    norm_num at hch
    simpa [norm_sub_rev] using hch
  have hchord_right : (1 / 2 : ℝ) * ε ≤ ‖γ₁ γ₁.b - γ₂ ε‖ := by
    rw [hjoin]
    have hch := hchord₂ 0 ⟨le_rfl, hb₂.le⟩ ε ⟨hε0.le, hε_b₂.le⟩
      (by rw [sub_zero, abs_of_pos hε0]; exact hε_r₂)
    rw [sub_zero, abs_of_pos hε0] at hch
    norm_num at hch
    simpa [norm_sub_rev] using hch
  have hsplit := varifoldInner_four_blocks p.1 p.2 γ₁ γ₂ hc₁a hc₁b hc₂a hε_b₂
  have hb_ll : varifoldInner p.1 p.2
      (γ₁.subcurve le_rfl hc₁a hc₁b.le) (γ₂.subcurve le_rfl hc₂a hε_b₂.le) ≤
      γ₁.b * ε * Real.exp (-((1 / 2 : ℝ) * ε) ^ 2 / p.1 ^ 2) := by
    have hle := varifoldInner_le_of_dist_ge (σ_x := p.1) (σ_t := p.2) (δ := (1 / 2 : ℝ) * ε)
      (by positivity)
      (γ₁ := γ₁.subcurve le_rfl hc₁a hc₁b.le) (γ₂ := γ₂.subcurve le_rfl hc₂a hε_b₂.le)
      fun s hs u hu ↦ by
        simp only [RegularCurve.subcurve_a, RegularCurve.subcurve_b,
          RegularCurve.subcurve_apply] at hs hu ⊢
        rw [u₁.1] at hs; rw [u₂.1] at hu
        exact hchord_left.trans (hA1 h₁ h₂ (γ₁.b - ε) ⟨by linarith, by linarith⟩
          s ⟨hs.1, by linarith [hs.2]⟩ 0 ⟨le_rfl, hb₂.le⟩ u ⟨hu.1, hu.2.trans hε_b₂.le⟩
          (by linarith [hs.2, hu.1]))
    have hlen1 : (γ₁.subcurve le_rfl hc₁a hc₁b.le).arcLength ≤ γ₁.b := by
      have hadd := γ₁.arcLength_subcurve_add hc₁a hc₁b
      have hpos := (γ₁.subcurve hc₁a.le hc₁b le_rfl).arcLength_pos
      linarith [u₁.arcLength_eq]
    have hlen2 : (γ₂.subcurve le_rfl hc₂a hε_b₂.le).arcLength = ε := by
      have hsub_u2 : (γ₂.subcurve le_rfl hc₂a hε_b₂.le).IsUnitSpeed :=
        ⟨u₂.1, fun t ht ↦ by
          rw [γ₂.speed_subcurve le_rfl hc₂a hε_b₂.le (u₂.1 ▸ ht)]
          exact u₂.2 t ⟨ht.1, ht.2.trans hε_b₂.le⟩⟩
      exact hsub_u2.arcLength_eq
    rw [hlen2] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlen1 hε0.le) (Real.exp_pos _).le)
  have hb_lr : varifoldInner p.1 p.2
      (γ₁.subcurve le_rfl hc₁a hc₁b.le) (γ₂.subcurve hc₂a.le hε_b₂ le_rfl) ≤
      γ₁.b * γ₂.b * Real.exp (-((1 / 2 : ℝ) * ε) ^ 2 / p.1 ^ 2) := by
    have hle := varifoldInner_le_of_dist_ge (σ_x := p.1) (σ_t := p.2) (δ := (1 / 2 : ℝ) * ε)
      (by positivity)
      (γ₁ := γ₁.subcurve le_rfl hc₁a hc₁b.le) (γ₂ := γ₂.subcurve hc₂a.le hε_b₂ le_rfl)
      fun s hs u hu ↦ by
        simp only [RegularCurve.subcurve_a, RegularCurve.subcurve_b,
          RegularCurve.subcurve_apply] at hs hu ⊢
        rw [u₁.1] at hs
        exact hchord_right.trans (hA1 h₁ h₂ γ₁.b ⟨hb₁.le, le_rfl⟩
          s ⟨hs.1, by linarith [hs.2]⟩ ε ⟨hε0.le, hε_b₂.le⟩ u ⟨hε0.le.trans hu.1, hu.2⟩
          (by linarith [hs.2, hu.1]))
    have hlen1 : (γ₁.subcurve le_rfl hc₁a hc₁b.le).arcLength ≤ γ₁.b := by
      have hadd := γ₁.arcLength_subcurve_add hc₁a hc₁b
      have hpos := (γ₁.subcurve hc₁a.le hc₁b le_rfl).arcLength_pos
      linarith [u₁.arcLength_eq]
    have hlen2 : (γ₂.subcurve hc₂a.le hε_b₂ le_rfl).arcLength ≤ γ₂.b := by
      have hadd := γ₂.arcLength_subcurve_add hc₂a hε_b₂
      have hpos := (γ₂.subcurve le_rfl hc₂a hε_b₂.le).arcLength_pos
      linarith [u₂.arcLength_eq]
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hlen1 hlen2 (RegularCurve.arcLength_pos _).le hb₁.le) (Real.exp_pos _).le)
  have hb_rl : varifoldInner p.1 p.2
      (γ₁.subcurve hc₁a.le hc₁b le_rfl) (γ₂.subcurve le_rfl hc₂a hε_b₂.le) ≤
      ε ^ 2 := by
    have hle := varifoldInner_le_mul_arcLength p.1 p.2
      (γ₁.subcurve hc₁a.le hc₁b le_rfl) (γ₂.subcurve le_rfl hc₂a hε_b₂.le)
    have hlen1 : (γ₁.subcurve hc₁a.le hc₁b le_rfl).arcLength = ε := by
      have h1 := γ₁.arcLength_subcurve_add hc₁a hc₁b
      have hsub_u : (γ₁.subcurve le_rfl hc₁a hc₁b.le).IsUnitSpeed :=
        ⟨u₁.1, fun t ht ↦ by
          rw [γ₁.speed_subcurve le_rfl hc₁a hc₁b.le (u₁.1 ▸ ht)]
          exact u₁.2 t ⟨ht.1, ht.2.trans hc₁b.le⟩⟩
      rw [hsub_u.arcLength_eq, u₁.arcLength_eq] at h1
      change (γ₁.b - ε) + (γ₁.subcurve hc₁a.le hc₁b le_rfl).arcLength = γ₁.b at h1
      linarith
    have hlen2 : (γ₂.subcurve le_rfl hc₂a hε_b₂.le).arcLength = ε := by
      have hsub_u2 : (γ₂.subcurve le_rfl hc₂a hε_b₂.le).IsUnitSpeed :=
        ⟨u₂.1, fun t ht ↦ by
          rw [γ₂.speed_subcurve le_rfl hc₂a hε_b₂.le (u₂.1 ▸ ht)]
          exact u₂.2 t ⟨ht.1, ht.2.trans hε_b₂.le⟩⟩
      exact hsub_u2.arcLength_eq
    rw [hlen1, hlen2, ← sq] at hle; exact hle
  have hb_rr : varifoldInner p.1 p.2
      (γ₁.subcurve hc₁a.le hc₁b le_rfl) (γ₂.subcurve hc₂a.le hε_b₂ le_rfl) ≤
      ε * γ₂.b * Real.exp (-((1 / 2 : ℝ) * ε) ^ 2 / p.1 ^ 2) := by
    have hle := varifoldInner_le_of_dist_ge (σ_x := p.1) (σ_t := p.2) (δ := (1 / 2 : ℝ) * ε)
      (by positivity)
      (γ₁ := γ₁.subcurve hc₁a.le hc₁b le_rfl) (γ₂ := γ₂.subcurve hc₂a.le hε_b₂ le_rfl)
      fun s hs u hu ↦ by
        simp only [RegularCurve.subcurve_a, RegularCurve.subcurve_b,
          RegularCurve.subcurve_apply] at hs hu ⊢
        exact hchord_right.trans (hA1 h₁ h₂ γ₁.b ⟨hb₁.le, le_rfl⟩
          s ⟨(by linarith : 0 ≤ γ₁.b - ε).trans hs.1, hs.2⟩
          ε ⟨hε0.le, hε_b₂.le⟩ u ⟨hε0.le.trans hu.1, hu.2⟩
          (by linarith [hs.2, hu.1]))
    have hlen1 : (γ₁.subcurve hc₁a.le hc₁b le_rfl).arcLength = ε := by
      have h1 := γ₁.arcLength_subcurve_add hc₁a hc₁b
      have hsub_u : (γ₁.subcurve le_rfl hc₁a hc₁b.le).IsUnitSpeed :=
        ⟨u₁.1, fun t ht ↦ by
          rw [γ₁.speed_subcurve le_rfl hc₁a hc₁b.le (u₁.1 ▸ ht)]
          exact u₁.2 t ⟨ht.1, ht.2.trans hc₁b.le⟩⟩
      rw [hsub_u.arcLength_eq, u₁.arcLength_eq] at h1
      change (γ₁.b - ε) + (γ₁.subcurve hc₁a.le hc₁b le_rfl).arcLength = γ₁.b at h1
      linarith
    have hlen2 : (γ₂.subcurve hc₂a.le hε_b₂ le_rfl).arcLength ≤ γ₂.b := by
      have hadd := γ₂.arcLength_subcurve_add hc₂a hε_b₂
      have hpos := (γ₂.subcurve le_rfl hc₂a hε_b₂.le).arcLength_pos
      linarith [u₂.arcLength_eq]
    rw [hlen1] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlen2 hε0.le) (Real.exp_pos _).le)
  have hexp_id : Real.exp (-((1 / 2 : ℝ) * ε) ^ 2 / p.1 ^ 2) =
      Real.exp (-(1 / 4 : ℝ) * p.1 ^ (-1 / 2 : ℝ)) := by
    congr 1
    have h1 : ((1 / 2 : ℝ) * ε) ^ 2 = (1 / 4 : ℝ) * p.1 ^ (3 / 2 : ℝ) := by
      dsimp [ε]
      rw [mul_pow, ← Real.rpow_natCast (p.1 ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hx0.le]
      norm_num
    rw [h1, neg_div, mul_div_assoc, ← Real.rpow_natCast p.1 2, ← Real.rpow_sub hx0]
    norm_num
  have hε_sq_id : ε ^ 2 = p.1 ^ (1 / 2 : ℝ) * p.1 := by
    dsimp [ε]
    rw [← Real.rpow_natCast (p.1 ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hx0.le,
      ← Real.rpow_add_one hx0.ne']
    norm_num
  have hε_id : ε = p.1 ^ (-1 / 4 : ℝ) * p.1 := by
    dsimp [ε]
    rw [← Real.rpow_add_one hx0.ne']
    norm_num
  have hden_lb : csum * p.1 ≤
      ‖varifoldInner p.1 p.2 γ₁ γ₁ + varifoldInner p.1 p.2 γ₂ γ₂‖ := by
    rw [Real.norm_of_nonneg (add_nonneg (varifoldInner_nonneg _ _ _ _)
      (varifoldInner_nonneg _ _ _ _))]
    dsimp [csum]; linarith
  rw [Real.norm_of_nonneg (varifoldInner_nonneg _ _ _ _)]
  have hsum_ub : varifoldInner p.1 p.2 γ₁ γ₂ ≤
      ((1 / csum) * p.1 ^ (1 / 2 : ℝ) +
       ((γ₁.b + γ₂.b) / csum) * p.1 ^ (-1 / 4 : ℝ) *
         Real.exp (-(1 / 4 : ℝ) * p.1 ^ (-1 / 2 : ℝ)) +
       (γ₁.b * γ₂.b / csum) * p.1 ^ (-1 : ℝ) *
         Real.exp (-(1 / 4 : ℝ) * p.1 ^ (-1 / 2 : ℝ))) *
      (csum * p.1) := by
    have hlin : varifoldInner p.1 p.2 γ₁ γ₂ ≤
        ε ^ 2 + (γ₁.b + γ₂.b) * ε * Real.exp (-(1 / 4 : ℝ) * p.1 ^ (-1 / 2 : ℝ)) +
        γ₁.b * γ₂.b * Real.exp (-(1 / 4 : ℝ) * p.1 ^ (-1 / 2 : ℝ)) := by
      rw [hsplit]
      rw [hexp_id] at hb_ll hb_lr hb_rr
      linarith
    refine hlin.trans_eq ?_
    rw [hε_sq_id, hε_id, Real.rpow_neg_one]
    field_simp [hcsum.ne', hx0.ne']
  have hden_pos : 0 < csum * p.1 := by positivity
  calc
    varifoldInner p.1 p.2 γ₁ γ₂
      ≤ ((1 / csum) * p.1 ^ (1 / 2 : ℝ) +
         ((γ₁.b + γ₂.b) / csum) * p.1 ^ (-1 / 4 : ℝ) *
           Real.exp (-(1 / 4 : ℝ) * p.1 ^ (-1 / 2 : ℝ)) +
         (γ₁.b * γ₂.b / csum) * p.1 ^ (-1 : ℝ) *
           Real.exp (-(1 / 4 : ℝ) * p.1 ^ (-1 / 2 : ℝ))) *
        (csum * p.1) := hsum_ub
    _ ≤ η * ‖varifoldInner p.1 p.2 γ₁ γ₁ + varifoldInner p.1 p.2 γ₂ γ₂‖ :=
        mul_le_mul hbound hden_lb hden_pos.le hη.le

/-- **Lemma 2** (, Eq. 10 ): for distinct child edges
$i < j$ and $i < k$ ($j \neq k$) branching from $i$ under Assumptions 2 and 3,
$\langle \mu_{\gamma_{x_i, x_j}}, \mu_{\gamma_{x_i, x_k}} \rangle_{W^\ast}
= o\big(\|\mu_{\gamma_{x_i, x_j}}\|_{W^\ast}^2 + \|\mu_{\gamma_{x_i, x_k}}\|_{W^\ast}^2\big)$
as $\sigma_x, \sigma_t \to 0$ with $\sigma_x \asymp \sigma_t$. -/
theorem lemma2_branching_edges {V : Type*} {d : ℕ} (ETree : EmbeddedRootedTree V d)
    (hA2 : ETree.SatisfiesAssumption2) (hA3 : ETree.SatisfiesAssumption3)
    {i j k : V} (h₁ : ETree.hT.IsChild ETree.r i j) (h₂ : ETree.hT.IsChild ETree.r i k)
    (hjk : j ≠ k) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦ varifoldInner p.1 p.2 (ETree.edgeCurve h₁) (ETree.edgeCurve h₂))
      =o[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦
      varifoldInner p.1 p.2 (ETree.edgeCurve h₁) (ETree.edgeCurve h₁) +
      varifoldInner p.1 p.2 (ETree.edgeCurve h₂) (ETree.edgeCurve h₂)) := by
  let γ₁ := ETree.edgeCurve h₁
  let γ₂ := ETree.edgeCurve h₂
  have u₁ : γ₁.IsUnitSpeed := ETree.edgeUnitSpeed h₁
  have u₂ : γ₂.IsUnitSpeed := ETree.edgeUnitSpeed h₂
  have hb₁ : 0 < γ₁.b := u₁.1 ▸ γ₁.hab
  have hb₂ : 0 < γ₂.b := u₂.1 ▸ γ₂.hab
  obtain ⟨U, hU_nhds, a, ha0, ha2, hA3_1, hA3_2⟩ := hA3 h₁ h₂ hjk
  have hcont₁ : ContinuousWithinAt γ₁ (Icc 0 γ₁.b) 0 :=
    (u₁.1 ▸ γ₁.continuousOn) 0 ⟨le_rfl, hb₁.le⟩
  have hcont₂ : ContinuousWithinAt γ₂ (Icc 0 γ₂.b) 0 :=
    (u₂.1 ▸ γ₂.continuousOn) 0 ⟨le_rfl, hb₂.le⟩
  have hU₁ : U ∈ 𝓝 (γ₁ 0) := by
    have h0 : γ₁ 0 = ETree.vertexPos i := by
      dsimp [γ₁]; rw [← u₁.1, ← RegularCurve.startPt_def]; exact ETree.edgeStart h₁
    rwa [h0]
  have hU₂ : U ∈ 𝓝 (γ₂ 0) := by
    have h0 : γ₂ 0 = ETree.vertexPos i := by
      dsimp [γ₂]; rw [← u₂.1, ← RegularCurve.startPt_def]; exact ETree.edgeStart h₂
    rwa [h0]
  have h_ev₁ : ∀ᶠ s in 𝓝[Icc 0 γ₁.b] 0, γ₁ s ∈ U := hcont₁.tendsto hU₁
  have h_ev₂ : ∀ᶠ u in 𝓝[Icc 0 γ₂.b] 0, γ₂ u ∈ U := hcont₂.tendsto hU₂
  have hev₁ : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ₁ s ∈ U :=
    h_ev₁.filter_mono
      (by rw [← nhdsWithin_Ioo_eq_nhdsGT hb₁]; exact nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hev₂ : ∀ᶠ u in 𝓝[>] (0 : ℝ), γ₂ u ∈ U :=
    h_ev₂.filter_mono
      (by rw [← nhdsWithin_Ioo_eq_nhdsGT hb₂]; exact nhdsWithin_mono 0 Ioo_subset_Icc_self)
  rw [eventually_nhdsGT_zero_iff] at hev₁ hev₂
  obtain ⟨r₁, hr₁, hrU₁⟩ := hev₁
  obtain ⟨r₂, hr₂, hrU₂⟩ := hev₂
  obtain ⟨c₁, hc₁, hlb₁⟩ := varifoldInner_self_ge_linear u₁ hk₁ hk₁₂
  obtain ⟨c₂, hc₂, hlb₂⟩ := varifoldInner_self_ge_linear u₂ hk₁ hk₁₂
  let r_tan : ℝ := if h : γ₁.unitTangent 0 = γ₂.unitTangent 0 then 1
    else ‖γ₁.unitTangent 0 - γ₂.unitTangent 0‖ ^ (1 / a)
  have hr_tan : 0 < r_tan := by
    dsimp [r_tan]
    split_ifs with h
    · exact zero_lt_one
    · exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
  let r₀ : ℝ := min (min (γ₁.b / 2) (γ₂.b / 2)) (min (min (r₁ / 2) (r₂ / 2)) r_tan)
  have hr₀ : 0 < r₀ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) hr_tan)
  let pExp : ℝ := (1 / 2 + 1 / a) / 2
  have hp_gt : 1 / 2 < pExp := by
    dsimp [pExp]
    have : 1 / 2 < 1 / a := one_div_lt_one_div_of_lt ha0 ha2
    linarith
  have hp_lt : pExp < 1 / a := by
    dsimp [pExp]
    have : 1 / 2 < 1 / a := one_div_lt_one_div_of_lt ha0 ha2
    linarith
  have hp_pos : 0 < pExp := by linarith
  let α₁ : ℝ := 2 * pExp - 1
  have hα₁ : 0 < α₁ := by dsimp [α₁]; linarith
  let β : ℝ := 2 - 2 * a * pExp
  have hβ : 0 < β := by
    dsimp [β]
    have hmul : a * pExp < 1 := (lt_div_iff₀' ha0).mp hp_lt
    linarith
  have hk₂ : 0 < k₂ := lt_of_lt_of_le hk₁ hk₁₂
  let cExp : ℝ := 1 / k₂ ^ 2
  have hcExp : 0 < cExp := by positivity
  let csum : ℝ := c₁ + c₂
  have hcsum : 0 < csum := add_pos hc₁ hc₂
  have hlim_tot : Tendsto (fun x : ℝ ↦
      (1 / csum) * x ^ α₁ +
      ((γ₁.b + γ₂.b) / csum) * x ^ (pExp - 1) * Real.exp (-cExp * x ^ (-β)) +
      (γ₁.b * γ₂.b / csum) * x ^ (-1 : ℝ) * Real.exp (-cExp * x ^ (-β)))
      (𝓝[>] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℝ ↦ (1 / csum) * x ^ α₁) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (tendsto_rpow_nhdsGT_zero hα₁).const_mul (1 / csum)
      rwa [mul_zero] at h0
    have ht2 : Tendsto (fun x : ℝ ↦ ((γ₁.b + γ₂.b) / csum) * x ^ (pExp - 1) *
        Real.exp (-cExp * x ^ (-β))) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (tendsto_rpow_mul_exp_neg_rpow (pExp - 1) hβ hcExp).const_mul
        ((γ₁.b + γ₂.b) / csum)
      rw [mul_zero] at h0
      convert h0 using 1
      ext x; ring
    have ht3 : Tendsto (fun x : ℝ ↦ (γ₁.b * γ₂.b / csum) * x ^ (-1 : ℝ) *
        Real.exp (-cExp * x ^ (-β))) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (tendsto_rpow_mul_exp_neg_rpow (-1 : ℝ) hβ hcExp).const_mul
        (γ₁.b * γ₂.b / csum)
      rw [mul_zero] at h0
      convert h0 using 1
      ext x; ring
    simpa only [add_zero] using (ht1.add ht2).add ht3
  rw [isLittleO_iff]
  intro η hη
  have hr_lim := tendsto_rpow_nhdsGT_zero hp_pos
  have hev_x : ∀ᶠ x : ℝ in 𝓝[>] 0,
      0 < x ∧ x ^ pExp < r₀ ∧
      (1 / csum) * x ^ α₁ +
      ((γ₁.b + γ₂.b) / csum) * x ^ (pExp - 1) * Real.exp (-cExp * x ^ (-β)) +
      (γ₁.b * γ₂.b / csum) * x ^ (-1 : ℝ) * Real.exp (-cExp * x ^ (-β)) ≤ η :=
    Filter.Eventually.and self_mem_nhdsWithin
      ((hr_lim.eventually (gt_mem_nhds hr₀)).and (hlim_tot.eventually (ge_mem_nhds hη)))
  have hev_prod : ∀ᶠ p : ℝ × ℝ in varifoldScaleFilter k₁ k₂,
      0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ k₂ * p.1 ∧ p.1 ^ pExp < r₀ ∧
      (1 / csum) * p.1 ^ α₁ +
      ((γ₁.b + γ₂.b) / csum) * p.1 ^ (pExp - 1) * Real.exp (-cExp * p.1 ^ (-β)) +
      (γ₁.b * γ₂.b / csum) * p.1 ^ (-1 : ℝ) * Real.exp (-cExp * p.1 ^ (-β)) ≤ η := by
    rw [varifoldScaleFilter, Filter.eventually_inf_principal]
    have hpos_x : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    have hpos_t : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
    exact (((hpos_x.and hev_x).prod_inl (𝓝[>] (0 : ℝ))).and
      (Filter.Eventually.prod_inr hpos_t (𝓝[>] (0 : ℝ)))).mono
      fun p ⟨⟨hx0, hx⟩, ht0⟩ ⟨_, hk2⟩ ↦ ⟨hx0, ht0, hk2, hx.2⟩
  filter_upwards [hlb₁, hlb₂, hev_prod] with p h1 h2 ⟨hx0, ht0, hk2, hε_r₀, hbound⟩
  let ε : ℝ := p.1 ^ pExp
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hx0 _
  have hε_b₁ : ε < γ₁.b := lt_of_lt_of_le (lt_of_lt_of_le hε_r₀ (min_le_left _ _))
    ((min_le_left _ _).trans (by linarith))
  have hε_b₂ : ε < γ₂.b := lt_of_lt_of_le (lt_of_lt_of_le hε_r₀ (min_le_left _ _))
    ((min_le_right _ _).trans (by linarith))
  have hε_r₁ : ε < r₁ := lt_of_lt_of_le
    ((lt_of_lt_of_le hε_r₀ (min_le_right _ _)).trans_le (min_le_left _ _))
    ((min_le_left _ _).trans (by linarith))
  have hε_r₂ : ε < r₂ := lt_of_lt_of_le
    ((lt_of_lt_of_le hε_r₀ (min_le_right _ _)).trans_le (min_le_left _ _))
    ((min_le_right _ _).trans (by linarith))
  have hε_rtan : ε < r_tan :=
    (lt_of_lt_of_le hε_r₀ (min_le_right _ _)).trans_le (min_le_right _ _)
  have hε_U₁ : γ₁ ε ∈ U := hrU₁ ε hε0 hε_r₁
  have hε_U₂ : γ₂ ε ∈ U := hrU₂ ε hε0 hε_r₂
  have ht_left : ε ^ a ≤ ‖γ₁.unitTangent ε - γ₂.unitTangent 0‖ := by
    have hbase := hA2 h₁ h₂ hjk 0 ⟨le_rfl, hb₁.le⟩ ε ⟨hε0.le, hε_b₁.le⟩
      0 ⟨le_rfl, hb₂.le⟩ 0 ⟨le_rfl, hb₂.le⟩ (by linarith)
    have ha3 := hA3_1 ε ⟨hε0.le, hε_b₁.le⟩ hε_U₁
    by_cases htan_eq : γ₁.unitTangent 0 = γ₂.unitTangent 0
    · rwa [← htan_eq]
    · have hrt_eq : r_tan = ‖γ₁.unitTangent 0 - γ₂.unitTangent 0‖ ^ (1 / a) := by
        simp [r_tan, htan_eq]
      rw [hrt_eq] at hε_rtan
      have hsmall : ε ^ a ≤ ‖γ₁.unitTangent 0 - γ₂.unitTangent 0‖ := by
        calc
          ε ^ a ≤ (‖γ₁.unitTangent 0 - γ₂.unitTangent 0‖ ^ (1 / a)) ^ a :=
            Real.rpow_le_rpow hε0.le hε_rtan.le ha0.le
          _ = ‖γ₁.unitTangent 0 - γ₂.unitTangent 0‖ := by
            rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel ha0.ne', Real.rpow_one]
      exact hsmall.trans hbase
  have ht_right : ε ^ a ≤ ‖γ₁.unitTangent 0 - γ₂.unitTangent ε‖ := by
    have hbase := hA2 h₁ h₂ hjk 0 ⟨le_rfl, hb₁.le⟩ 0 ⟨le_rfl, hb₁.le⟩
      0 ⟨le_rfl, hb₂.le⟩ ε ⟨hε0.le, hε_b₂.le⟩ (by linarith)
    have ha3 := hA3_2 ε ⟨hε0.le, hε_b₂.le⟩ hε_U₂
    by_cases htan_eq : γ₁.unitTangent 0 = γ₂.unitTangent 0
    · rw [htan_eq, norm_sub_rev]; exact ha3
    · have hrt_eq : r_tan = ‖γ₁.unitTangent 0 - γ₂.unitTangent 0‖ ^ (1 / a) := by
        simp [r_tan, htan_eq]
      rw [hrt_eq] at hε_rtan
      have hsmall : ε ^ a ≤ ‖γ₁.unitTangent 0 - γ₂.unitTangent 0‖ := by
        calc
          ε ^ a ≤ (‖γ₁.unitTangent 0 - γ₂.unitTangent 0‖ ^ (1 / a)) ^ a :=
            Real.rpow_le_rpow hε0.le hε_rtan.le ha0.le
          _ = ‖γ₁.unitTangent 0 - γ₂.unitTangent 0‖ := by
            rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel ha0.ne', Real.rpow_one]
      exact hsmall.trans hbase
  have hc₁a : γ₁.a < ε := by rw [u₁.1]; exact hε0
  have hc₂a : γ₂.a < ε := by rw [u₂.1]; exact hε0
  have hsplit := varifoldInner_four_blocks p.1 p.2 γ₁ γ₂ hc₁a hε_b₁ hc₂a hε_b₂
  have hb_ll : varifoldInner p.1 p.2
      (γ₁.subcurve le_rfl hc₁a hε_b₁.le) (γ₂.subcurve le_rfl hc₂a hε_b₂.le) ≤
      ε ^ 2 := by
    have hle := varifoldInner_le_mul_arcLength p.1 p.2
      (γ₁.subcurve le_rfl hc₁a hε_b₁.le) (γ₂.subcurve le_rfl hc₂a hε_b₂.le)
    have hlen1 : (γ₁.subcurve le_rfl hc₁a hε_b₁.le).arcLength = ε := by
      have hsub_u1 : (γ₁.subcurve le_rfl hc₁a hε_b₁.le).IsUnitSpeed :=
        ⟨u₁.1, fun t ht ↦ by
          rw [γ₁.speed_subcurve le_rfl hc₁a hε_b₁.le (u₁.1 ▸ ht)]
          exact u₁.2 t ⟨ht.1, ht.2.trans hε_b₁.le⟩⟩
      exact hsub_u1.arcLength_eq
    have hlen2 : (γ₂.subcurve le_rfl hc₂a hε_b₂.le).arcLength = ε := by
      have hsub_u2 : (γ₂.subcurve le_rfl hc₂a hε_b₂.le).IsUnitSpeed :=
        ⟨u₂.1, fun t ht ↦ by
          rw [γ₂.speed_subcurve le_rfl hc₂a hε_b₂.le (u₂.1 ▸ ht)]
          exact u₂.2 t ⟨ht.1, ht.2.trans hε_b₂.le⟩⟩
      exact hsub_u2.arcLength_eq
    rw [hlen1, hlen2, ← sq] at hle; exact hle
  have hb_lr : varifoldInner p.1 p.2
      (γ₁.subcurve le_rfl hc₁a hε_b₁.le) (γ₂.subcurve hc₂a.le hε_b₂ le_rfl) ≤
      ε * γ₂.b * Real.exp (-(ε ^ a) ^ 2 / p.2 ^ 2) := by
    have hle := varifoldInner_le_of_tangent_dist_ge (σ_x := p.1) (σ_t := p.2) (δ := ε ^ a)
      (by positivity)
      (γ₁ := γ₁.subcurve le_rfl hc₁a hε_b₁.le) (γ₂ := γ₂.subcurve hc₂a.le hε_b₂ le_rfl)
      fun s hs u hu ↦ by
        simp only [RegularCurve.subcurve_a, RegularCurve.subcurve_b] at hs hu
        rw [u₁.1] at hs
        rw [γ₁.unitTangent_subcurve le_rfl hc₁a hε_b₁.le (u₁.1 ▸ hs),
          γ₂.unitTangent_subcurve hc₂a.le hε_b₂ le_rfl hu]
        exact ht_right.trans (hA2 h₁ h₂ hjk 0 ⟨le_rfl, hb₁.le⟩ s ⟨hs.1, hs.2.trans hε_b₁.le⟩
          ε ⟨hε0.le, hε_b₂.le⟩ u ⟨hε0.le.trans hu.1, hu.2⟩ (by linarith [hs.1, hu.1]))
    have hlen1 : (γ₁.subcurve le_rfl hc₁a hε_b₁.le).arcLength = ε := by
      have hsub_u1 : (γ₁.subcurve le_rfl hc₁a hε_b₁.le).IsUnitSpeed :=
        ⟨u₁.1, fun t ht ↦ by
          rw [γ₁.speed_subcurve le_rfl hc₁a hε_b₁.le (u₁.1 ▸ ht)]
          exact u₁.2 t ⟨ht.1, ht.2.trans hε_b₁.le⟩⟩
      exact hsub_u1.arcLength_eq
    have hlen2 : (γ₂.subcurve hc₂a.le hε_b₂ le_rfl).arcLength ≤ γ₂.b := by
      have hadd := γ₂.arcLength_subcurve_add hc₂a hε_b₂
      have hpos := (γ₂.subcurve le_rfl hc₂a hε_b₂.le).arcLength_pos
      linarith [u₂.arcLength_eq]
    rw [hlen1] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlen2 hε0.le) (Real.exp_pos _).le)
  have hb_rl : varifoldInner p.1 p.2
      (γ₁.subcurve hc₁a.le hε_b₁ le_rfl) (γ₂.subcurve le_rfl hc₂a hε_b₂.le) ≤
      γ₁.b * ε * Real.exp (-(ε ^ a) ^ 2 / p.2 ^ 2) := by
    have hle := varifoldInner_le_of_tangent_dist_ge (σ_x := p.1) (σ_t := p.2) (δ := ε ^ a)
      (by positivity)
      (γ₁ := γ₁.subcurve hc₁a.le hε_b₁ le_rfl) (γ₂ := γ₂.subcurve le_rfl hc₂a hε_b₂.le)
      fun s hs u hu ↦ by
        simp only [RegularCurve.subcurve_a, RegularCurve.subcurve_b] at hs hu
        rw [u₂.1] at hu
        rw [γ₁.unitTangent_subcurve hc₁a.le hε_b₁ le_rfl hs,
          γ₂.unitTangent_subcurve le_rfl hc₂a hε_b₂.le (u₂.1 ▸ hu)]
        exact ht_left.trans (hA2 h₁ h₂ hjk ε ⟨hε0.le, hε_b₁.le⟩ s ⟨hε0.le.trans hs.1, hs.2⟩
          0 ⟨le_rfl, hb₂.le⟩ u ⟨hu.1, hu.2.trans hε_b₂.le⟩ (by linarith [hs.1, hu.1]))
    have hlen1 : (γ₁.subcurve hc₁a.le hε_b₁ le_rfl).arcLength ≤ γ₁.b := by
      have hadd := γ₁.arcLength_subcurve_add hc₁a hε_b₁
      have hpos := (γ₁.subcurve le_rfl hc₁a hε_b₁.le).arcLength_pos
      linarith [u₁.arcLength_eq]
    have hlen2 : (γ₂.subcurve le_rfl hc₂a hε_b₂.le).arcLength = ε := by
      have hsub_u2 : (γ₂.subcurve le_rfl hc₂a hε_b₂.le).IsUnitSpeed :=
        ⟨u₂.1, fun t ht ↦ by
          rw [γ₂.speed_subcurve le_rfl hc₂a hε_b₂.le (u₂.1 ▸ ht)]
          exact u₂.2 t ⟨ht.1, ht.2.trans hε_b₂.le⟩⟩
      exact hsub_u2.arcLength_eq
    rw [hlen2] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlen1 hε0.le) (Real.exp_pos _).le)
  have hb_rr : varifoldInner p.1 p.2
      (γ₁.subcurve hc₁a.le hε_b₁ le_rfl) (γ₂.subcurve hc₂a.le hε_b₂ le_rfl) ≤
      γ₁.b * γ₂.b * Real.exp (-(ε ^ a) ^ 2 / p.2 ^ 2) := by
    have hle := varifoldInner_le_of_tangent_dist_ge (σ_x := p.1) (σ_t := p.2) (δ := ε ^ a)
      (by positivity)
      (γ₁ := γ₁.subcurve hc₁a.le hε_b₁ le_rfl) (γ₂ := γ₂.subcurve hc₂a.le hε_b₂ le_rfl)
      fun s hs u hu ↦ by
        simp only [RegularCurve.subcurve_a, RegularCurve.subcurve_b] at hs hu
        rw [γ₁.unitTangent_subcurve hc₁a.le hε_b₁ le_rfl hs,
          γ₂.unitTangent_subcurve hc₂a.le hε_b₂ le_rfl hu]
        exact ht_right.trans (hA2 h₁ h₂ hjk 0 ⟨le_rfl, hb₁.le⟩ s ⟨hε0.le.trans hs.1, hs.2⟩
          ε ⟨hε0.le, hε_b₂.le⟩ u ⟨hε0.le.trans hu.1, hu.2⟩ (by linarith [hs.1, hu.1]))
    have hlen1 : (γ₁.subcurve hc₁a.le hε_b₁ le_rfl).arcLength ≤ γ₁.b := by
      have hadd := γ₁.arcLength_subcurve_add hc₁a hε_b₁
      have hpos := (γ₁.subcurve le_rfl hc₁a hε_b₁.le).arcLength_pos
      linarith [u₁.arcLength_eq]
    have hlen2 : (γ₂.subcurve hc₂a.le hε_b₂ le_rfl).arcLength ≤ γ₂.b := by
      have hadd := γ₂.arcLength_subcurve_add hc₂a hε_b₂
      have hpos := (γ₂.subcurve le_rfl hc₂a hε_b₂.le).arcLength_pos
      linarith [u₂.arcLength_eq]
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hlen1 hlen2 (RegularCurve.arcLength_pos _).le hb₁.le) (Real.exp_pos _).le)
  have hexp_ub : Real.exp (-(ε ^ a) ^ 2 / p.2 ^ 2) ≤
      Real.exp (-cExp * p.1 ^ (-β)) := by
    apply Real.exp_le_exp.mpr
    have hεa_sq : (ε ^ a) ^ 2 = p.1 ^ (2 * a * pExp) := by
      dsimp [ε]
      rw [← Real.rpow_mul hx0.le, ← Real.rpow_natCast (p.1 ^ (pExp * a)) 2,
        ← Real.rpow_mul hx0.le]
      congr 1; ring
    have hp2_sq : p.2 ^ 2 ≤ (k₂ * p.1) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos ht0, abs_of_nonneg (by positivity)]; exact hk2)
    have hdiv : (ε ^ a) ^ 2 / (k₂ * p.1) ^ 2 ≤ (ε ^ a) ^ 2 / p.2 ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ht0) hp2_sq
    have hrew : (ε ^ a) ^ 2 / (k₂ * p.1) ^ 2 = cExp * p.1 ^ (-β) := by
      rw [hεa_sq, mul_pow, div_mul_eq_div_div,
        div_eq_mul_inv (p.1 ^ (2 * a * pExp) / k₂ ^ 2),
        ← Real.rpow_natCast p.1 2, ← Real.rpow_neg hx0.le]
      dsimp [cExp, β]
      calc
        p.1 ^ (2 * a * pExp) / k₂ ^ 2 * p.1 ^ (-(2 : ℝ))
          = (1 / k₂ ^ 2) * (p.1 ^ (2 * a * pExp) * p.1 ^ (-(2 : ℝ))) := by ring
        _ = (1 / k₂ ^ 2) * p.1 ^ (-(2 - 2 * a * pExp)) := by
            rw [← Real.rpow_add hx0]; congr 2; ring
    rw [neg_div]
    linarith
  have hε_sq_id : ε ^ 2 = p.1 ^ α₁ * p.1 := by
    dsimp [ε, α₁]
    rw [← Real.rpow_natCast (p.1 ^ pExp) 2, ← Real.rpow_mul hx0.le,
      ← Real.rpow_add_one hx0.ne']
    congr 1; ring
  have hε_id : ε = p.1 ^ (pExp - 1) * p.1 := by
    dsimp [ε]
    rw [← Real.rpow_add_one hx0.ne']
    congr 1; ring
  have hden_lb : csum * p.1 ≤
      ‖varifoldInner p.1 p.2 γ₁ γ₁ + varifoldInner p.1 p.2 γ₂ γ₂‖ := by
    rw [Real.norm_of_nonneg (add_nonneg (varifoldInner_nonneg _ _ _ _)
      (varifoldInner_nonneg _ _ _ _))]
    dsimp [csum]; linarith
  rw [Real.norm_of_nonneg (varifoldInner_nonneg _ _ _ _)]
  have hsum_ub : varifoldInner p.1 p.2 γ₁ γ₂ ≤
      ((1 / csum) * p.1 ^ α₁ +
       ((γ₁.b + γ₂.b) / csum) * p.1 ^ (pExp - 1) * Real.exp (-cExp * p.1 ^ (-β)) +
       (γ₁.b * γ₂.b / csum) * p.1 ^ (-1 : ℝ) * Real.exp (-cExp * p.1 ^ (-β))) *
      (csum * p.1) := by
    have hlin : varifoldInner p.1 p.2 γ₁ γ₂ ≤
        ε ^ 2 + (γ₁.b + γ₂.b) * ε * Real.exp (-cExp * p.1 ^ (-β)) +
        γ₁.b * γ₂.b * Real.exp (-cExp * p.1 ^ (-β)) := by
      rw [hsplit]
      have hlr' := hb_lr.trans (mul_le_mul_of_nonneg_left hexp_ub (by positivity))
      have hrl' := hb_rl.trans (mul_le_mul_of_nonneg_left hexp_ub (by positivity))
      have hrr' := hb_rr.trans (mul_le_mul_of_nonneg_left hexp_ub (by positivity))
      linarith
    refine hlin.trans_eq ?_
    rw [hε_sq_id, hε_id, Real.rpow_neg_one]
    field_simp [hcsum.ne', hx0.ne']
  have hden_pos : 0 < csum * p.1 := by positivity
  calc
    varifoldInner p.1 p.2 γ₁ γ₂
      ≤ ((1 / csum) * p.1 ^ α₁ +
         ((γ₁.b + γ₂.b) / csum) * p.1 ^ (pExp - 1) * Real.exp (-cExp * p.1 ^ (-β)) +
         (γ₁.b * γ₂.b / csum) * p.1 ^ (-1 : ℝ) * Real.exp (-cExp * p.1 ^ (-β))) *
        (csum * p.1) := hsum_ub
    _ ≤ η * ‖varifoldInner p.1 p.2 γ₁ γ₁ + varifoldInner p.1 p.2 γ₂ γ₂‖ :=
        mul_le_mul hbound hden_lb hden_pos.le hη.le

end EdgeOrthogonality

end Papers.arxiv_2604_02380
