module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Xie, Yijin Gao, "Joint Pricing and
   Innovation Control in Regulated Recycling-Rate Diffusion", arXiv:2604.01402,
   https://arxiv.org/abs/2604.01402. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01402.ShootingODE.System

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shooting Parameter Comparison, Crossing, and Asymptotic Bounds

This module proves the qualitative ODE bounds from Appendix A of Bowen Xie and Yijin Gao,
*Joint Pricing and Innovation Control in Regulated Recycling-Rate Diffusion* (`arXiv:2604.01402v1`),
in the bounded-price regime `0 < a₁ ≤ 1`, `cᵥ ≤ p₀`, under standard Lean axioms:

* Strict parameter monotonicity `shoot_comparison` (`k₂ < k₁` implies `W_{k₂} < W_{k₁}` on `(0, 1]`
  and `Y_{k₂} < Y_{k₁}` on `[0, 1]`, repairing the endpoint equality claim of
  `lemma: comparison lemma` in the source);
* Nontangential axis crossing `shootW_nontangential_zero` (`lemma: touch x axis tangentially`) and
  strict negativity after the first crossing (`shootW_neg_after_zero`);
* Predatory-pricing sign trichotomy `predatory_pricing_critical_point` (`remark: p_0 < c_v`);
* Small-`k` crossing `shoot_small_k` (`lemma: small k`) and large-`k` positivity `shoot_large_k`
  (repaired `lemma: large k`, without the unproved local-maximum claim).

## Source correspondence

* `main.tex` (`arXiv:2604.01402v1`), Appendix A:
  `lemma: comparison lemma`, `remark: p_0 < c_v`, `lemma: touch x axis tangentially`,
  `lemma: small k`, `lemma: large k`.
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2604_01402

section ShootingBounds

private lemma hasDerivWithinAt_Ico_slope_nonpos {f : ℝ → ℝ} {d c : ℝ}
    (hc_pos : 0 < c) (hd : HasDerivWithinAt f d (Icc 0 1) c) (hc_le : c ≤ 1)
    (hnonneg : ∀ t ∈ Ico (0 : ℝ) c, f c ≤ f t) : d ≤ 0 := by
  have hd_sub : HasDerivWithinAt f d (Icc 0 c) c := hd.mono (Icc_subset_Icc_right hc_le)
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp hd_sub
  have htend_lt : Tendsto (slope f c) (𝓝[Ico (0 : ℝ) c] c) (𝓝 d) :=
    htend.mono_left (nhdsWithin_mono c fun t ht ↦ ⟨⟨ht.1, ht.2.le⟩, ht.2.ne⟩)
  have : (𝓝[Ico (0 : ℝ) c] c).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hc_pos.ne]
    exact ⟨hc_pos.le, le_rfl⟩
  have hev : ∀ᶠ t in 𝓝[Ico (0 : ℝ) c] c, slope f c t ≤ 0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hnonneg t ht)) (sub_neg.mpr ht.2).le
  exact le_of_tendsto htend_lt hev

/-- Repaired **Comparison Lemma** (`lemma: comparison lemma`): for `k₂ < k₁`,
`W_{k₂}(x) < W_{k₁}(x)` strictly on all of `(0, 1]` (not equal at `x = 1`) and
`Y_{k₂}(x) < Y_{k₁}(x)` strictly on `[0, 1]`. -/
theorem shoot_comparison {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₁ k₂ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hk : k₂ < k₁) :
    (∀ x ∈ Ioc (0 : ℝ) 1,
      shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₂ x < shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₁ x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₂ x < shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₁ x) := by
  let W₁ := shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₁
  let W₂ := shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₂
  let W₁' := shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₁
  let W₂' := shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₂
  let f : ℝ → ℝ := fun x ↦ W₁ x - W₂ x
  let f' : ℝ → ℝ := fun x ↦ W₁' x - W₂' x
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    (continuousOn_shootW hγ ha₁_le ha₂ k₁).sub (continuousOn_shootW hγ ha₁_le ha₂ k₂)
  have hf'_cont : ContinuousOn f' (Icc 0 1) :=
    (continuousOn_shootWDeriv hγ ha₁_le ha₂ k₁).sub
      (continuousOn_shootWDeriv hγ ha₁_le ha₂ k₂)
  have hf0 : f 0 = 0 := by simp [f, W₁, W₂]
  have hf'0 : f' 0 = k₁ - k₂ := by
    simp [f', W₁', W₂', shootWDeriv_zero hσ ha₁_le ha₂ hα]
  have hf_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x := fun x hx ↦
    (hasDerivWithinAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hx).sub
      (hasDerivWithinAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hx)
  have hW_lt : ∀ x ∈ Ioc (0 : ℝ) 1, W₂ x < W₁ x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₀, hx₀, hx₀_le⟩ := hcon
    have hf'_cont0 : ContinuousWithinAt f' (Icc 0 1) 0 := hf'_cont 0 ⟨le_rfl, zero_le_one⟩
    have hpos_near0 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, 0 < f' t :=
      hf'_cont0.eventually (Ioi_mem_nhds (by rw [hf'0]; linarith))
    obtain ⟨η, hη_pos, hη_mem⟩ := Metric.mem_nhdsWithin_iff.mp hpos_near0
    let δ₀ : ℝ := min (1 / 2) (η / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (half_pos hη_pos)
    have hδ₀_le : δ₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hf_pos_near0 : ∀ t ∈ Ioc (0 : ℝ) δ₀, 0 < f t := by
      intro t ht
      have hsub_icc : Icc 0 t ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc_right (ht.2.trans hδ₀_le)
      have hderiv_ioo : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt f (f' s) s := fun s hs ↦
        (hf_deriv s (hsub_icc (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le (ht.2.trans hδ₀_le)))
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht.1
        (hf_cont.mono hsub_icc) hderiv_ioo
      have hc_dist : dist c 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
        exact hc.2.trans_le (ht.2.trans ((min_le_right _ _).trans (half_lt_self hη_pos).le))
      have hfc_pos : 0 < f' c := hη_mem ⟨hc_dist, hsub_icc (Ioo_subset_Icc_self hc)⟩
      rw [hf0, sub_zero, sub_zero] at hslope
      have : 0 < f t / t := hslope ▸ hfc_pos
      exact (div_pos_iff_of_pos_right ht.1).mp this
    let S : Set ℝ := {x ∈ Icc δ₀ 1 | f x ≤ 0}
    have hS_ne : S.Nonempty := by
      have hx₀_ge : δ₀ < x₀ := by
        by_contra hx₀_lt
        push Not at hx₀_lt
        have := hf_pos_near0 x₀ ⟨hx₀.1, hx₀_lt⟩
        linarith [show f x₀ ≤ 0 from by dsimp only [f]; linarith]
      exact ⟨x₀, ⟨hx₀_ge.le, hx₀.2⟩, by dsimp only [f]; linarith⟩
    have hS_closed : IsClosed S :=
      hf_cont.mono (Icc_subset_Icc_left hδ₀_pos.le) |>.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨δ₀, fun _ hx ↦ hx.1.1⟩
    let a : ℝ := sInf S
    have ha_mem : a ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ha_ioc : a ∈ Ioc (0 : ℝ) 1 := ⟨hδ₀_pos.trans_le ha_mem.1.1, ha_mem.1.2⟩
    have hpos_before_a : ∀ s ∈ Ico (0 : ℝ) a, 0 ≤ f s := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [hf0]
      · by_cases hs_le_d : s ≤ δ₀
        · exact (hf_pos_near0 s ⟨hs_pos, hs_le_d⟩).le
        · push Not at hs_le_d
          by_contra hs_neg
          push Not at hs_neg
          have hs_mem : s ∈ S := ⟨⟨hs_le_d.le, hs.2.le.trans ha_ioc.2⟩, hs_neg.le⟩
          exact (csInf_le hS_bdd hs_mem).not_gt hs.2
    have hfa_nonneg : 0 ≤ f a := by
      have htend : ContinuousWithinAt f (Ico 0 a) a :=
        (hf_cont a (Ioc_subset_Icc_self ha_ioc)).mono (fun t ht ↦ ⟨ht.1, ht.2.le.trans ha_ioc.2⟩)
      have : (𝓝[Ico (0 : ℝ) a] a).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ha_ioc.1.ne]
        exact ⟨ha_ioc.1.le, le_rfl⟩
      exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin hpos_before_a)
    have hfa_zero : f a = 0 := le_antisymm ha_mem.2 hfa_nonneg
    have hWa_eq : W₁ a = W₂ a := sub_eq_zero.mp hfa_zero
    have hf'a_nonpos : f' a ≤ 0 :=
      hasDerivWithinAt_Ico_slope_nonpos ha_ioc.1 (hf_deriv a (Ioc_subset_Icc_self ha_ioc))
        ha_ioc.2 fun t ht ↦ by rw [hfa_zero]; exact hpos_before_a t ht
    have heq1 := shootW_integral_eq (σ := σ) (γ := γ) (δ := δ) (a₀ := a₀) (a₁ := a₁) (a₂ := a₂)
      (cᵥ := cᵥ) (α := α) (C_L := C_L) (p₀ := p₀) (k := k₁) hσ hγ ha₁_le ha₂
      (Ioc_subset_Icc_self ha_ioc)
    have heq2 := shootW_integral_eq (σ := σ) (γ := γ) (δ := δ) (a₀ := a₀) (a₁ := a₁) (a₂ := a₂)
      (cᵥ := cᵥ) (α := α) (C_L := C_L) (p₀ := p₀) (k := k₂) hσ hγ ha₁_le ha₂
      (Ioc_subset_Icc_self ha_ioc)
    have hint_diff : (∫ s in (0 : ℝ)..a, W₁ s) - (∫ s in (0 : ℝ)..a, W₂ s) =
        ∫ s in (0 : ℝ)..a, f s := by
      have hi1 : IntervalIntegrable W₁ volume 0 a := ((continuousOn_shootW hγ ha₁_le ha₂ k₁).mono
        (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ (Ioc_subset_Icc_self ha_ioc))).intervalIntegrable
      have hi2 : IntervalIntegrable W₂ volume 0 a := ((continuousOn_shootW hγ ha₁_le ha₂ k₂).mono
        (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ (Ioc_subset_Icc_self ha_ioc))).intervalIntegrable
      rw [← intervalIntegral.integral_sub hi1 hi2]
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..a, f s :=
      intervalIntegral.integral_nonneg ha_ioc.1.le fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · rw [hfa_zero]
        · exact hpos_before_a s ⟨hs.1, hlt⟩
    have hK_diff : α * shootInitY σ γ α C_L k₁ - α * shootInitY σ γ α C_L k₂ =
        (σ ^ 2 / 2) * (k₁ - k₂) := by
      rw [← mul_sub, shootInitY_sub]; field_simp [hα.ne']
    have hdiff_eq : (σ ^ 2 / 2) * f' a =
        α * (∫ s in (0 : ℝ)..a, f s) + (σ ^ 2 / 2) * (k₁ - k₂) := by
      have hsub := congrArg₂ (· - ·) heq1 heq2
      have hWa_eq' : shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₁ a =
          shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₂ a := hWa_eq
      rw [hWa_eq'] at hsub
      have hlhs : (σ ^ 2 / 2) * W₁' a - (σ ^ 2 / 2) * W₂' a = (σ ^ 2 / 2) * f' a := by
        dsimp only [f']; ring
      have hrhs : α * (∫ s in (0 : ℝ)..a, W₁ s) + α * shootInitY σ γ α C_L k₁ -
            (α * (∫ s in (0 : ℝ)..a, W₂ s) + α * shootInitY σ γ α C_L k₂) =
          α * (∫ s in (0 : ℝ)..a, f s) + (σ ^ 2 / 2) * (k₁ - k₂) := by
        rw [← hK_diff, ← hint_diff]; ring
      linarith
    have hlhs_le : (σ ^ 2 / 2) * f' a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg σ) zero_le_two) hf'a_nonpos
    have hrhs_pos : 0 < α * (∫ s in (0 : ℝ)..a, f s) + (σ ^ 2 / 2) * (k₁ - k₂) := by
      have hσ2 : 0 < σ ^ 2 / 2 := div_pos (sq_pos_iff.mpr hσ) zero_lt_two
      linarith [mul_nonneg hα.le hint_nn, mul_pos hσ2 (sub_pos.mpr hk)]
    linarith
  refine ⟨hW_lt, fun x hx ↦ ?_⟩
  rw [shootY_eq_integral hγ ha₁_le ha₂ hx, shootY_eq_integral hγ ha₁_le ha₂ hx]
  have hi1 : IntervalIntegrable W₁ volume 0 x := ((continuousOn_shootW hγ ha₁_le ha₂ k₁).mono
    (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable
  have hi2 : IntervalIntegrable W₂ volume 0 x := ((continuousOn_shootW hγ ha₁_le ha₂ k₂).mono
    (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable
  have hint_le : ∫ s in (0 : ℝ)..x, W₂ s ≤ ∫ s in (0 : ℝ)..x, W₁ s :=
    intervalIntegral.integral_mono_on hx.1 hi2 hi1 fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · dsimp only [W₁, W₂]; simp
      · exact (hW_lt s ⟨hs_pos, hs.2.trans hx.2⟩).le
  have hinit_lt : shootInitY σ γ α C_L k₂ < shootInitY σ γ α C_L k₁ := by
    have hσ2 : 0 < σ ^ 2 / (2 * α) := div_pos (sq_pos_iff.mpr hσ) (mul_pos zero_lt_two hα)
    have hdiff := shootInitY_sub σ γ α C_L k₁ k₂
    linarith [mul_pos hσ2 (sub_pos.mpr hk)]
  exact add_lt_add_of_le_of_lt hint_le hinit_lt

/-- Nontangential crossing (`lemma: touch x axis tangentially`): if `c ∈ (0, 1]` is a zero of
`W_k` with `W_k > 0` on `[0, c)`, then `W_k'(c) < 0`. -/
theorem shootW_nontangential_zero {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k c : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α)
    (hc : c ∈ Ioc (0 : ℝ) 1)
    (hpos : ∀ s ∈ Ico (0 : ℝ) c, 0 < shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k s)
    (hzero : shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k c = 0) :
    shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k c < 0 := by
  let W := shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k
  let W' := shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k
  have hle : W' c ≤ 0 :=
    hasDerivWithinAt_Ico_slope_nonpos hc.1
      (hasDerivWithinAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα (Ioc_subset_Icc_self hc))
      hc.2 fun t ht ↦ by rw [hzero]; exact (hpos t ht).le
  refine lt_of_le_of_ne hle ?_
  intro hzero'
  have hd2 := hasDerivWithinAt_shootWDeriv (C_L := C_L) (k := k) hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
    hc
  have hd2_val : (2 / σ ^ 2) * (γ * (1 - c) ^ (1 / (γ - 1)) * extF γ (W c) -
      (γ - 1) * (1 - c) ^ (γ / (γ - 1)) * extFDeriv γ (W c) * W' c +
      δ * c * W' c - extGDeriv a₀ a₁ a₂ cᵥ p₀ c + (α + δ) * W c) =
      -(2 / σ ^ 2) * extGDeriv a₀ a₁ a₂ cᵥ p₀ c := by
    rw [show W c = 0 from hzero, show W' c = 0 from hzero', extF_zero hγ, extFDeriv_zero hγ]; ring
  dsimp only [W, W'] at hd2_val
  rw [hd2_val] at hd2
  have hd_neg : -(2 / σ ^ 2) * extGDeriv a₀ a₁ a₂ cᵥ p₀ c < 0 := by
    have hσ2 : 0 < 2 / σ ^ 2 := div_pos zero_lt_two (sq_pos_iff.mpr hσ)
    have hG' : 0 < extGDeriv a₀ a₁ a₂ cᵥ p₀ c :=
      extGDeriv_pos_of_le_one ha₀ ha₁_le ha₂ hcᵥ hp₀ hc
    nlinarith
  have hd2_sub : HasDerivWithinAt W' (-(2 / σ ^ 2) * extGDeriv a₀ a₁ a₂ cᵥ p₀ c) (Icc 0 c) c :=
    hd2.mono (Icc_subset_Icc_right hc.2)
  have htend_lt : Tendsto (slope W' c) (𝓝[Ico (0 : ℝ) c] c)
      (𝓝 (-(2 / σ ^ 2) * extGDeriv a₀ a₁ a₂ cᵥ p₀ c)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd2_sub).mono_left
      (nhdsWithin_mono c fun t ht ↦ ⟨⟨ht.1, ht.2.le⟩, ht.2.ne⟩)
  have hev1 : ∀ᶠ t in 𝓝[Ico (0 : ℝ) c] c, slope W' c t < 0 := htend_lt (Iio_mem_nhds hd_neg)
  have hev_all : ∃ ε > 0, c - ε ≥ 0 ∧ ∀ s ∈ Ioo (c - ε) c, 0 < W' s := by
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hev1
    refine ⟨min (c / 2) (ε / 2), lt_min (half_pos hc.1) (half_pos hε_pos),
      by linarith [hc.1, min_le_left (c / 2) (ε / 2)], fun s hs ↦ ?_⟩
    have hs_dist : dist s c < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
      linarith [hs.1, min_le_right (c / 2) (ε / 2), hε_pos]
    have hsl := hε ⟨hs_dist, by linarith [hs.1, hc.1, min_le_left (c / 2) (ε / 2)], hs.2⟩
    change slope W' c s < 0 at hsl
    rw [slope_def_field, show W' c = 0 from hzero', sub_zero] at hsl
    exact pos_of_mul_neg_right (by simpa [div_eq_mul_inv, mul_comm] using hsl)
      (inv_neg''.mpr (sub_neg.mpr hs.2)).le
  obtain ⟨ε, hε_pos, hce_nn, hW'_pos⟩ := hev_all
  let a := c - ε / 2
  have ha_mem : a ∈ Ioo (c - ε) c := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have ha_ico : a ∈ Ico (0 : ℝ) c := ⟨by linarith [ha_mem.1], ha_mem.2⟩
  have hsub_icc : Icc a c ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha_ico.1 hc.2
  have hmvt := exists_hasDerivAt_eq_slope W W' ha_mem.2
    ((continuousOn_shootW hγ ha₁_le ha₂ k).mono hsub_icc)
    (fun s hs ↦ (hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
      ⟨ha_ico.1.trans_lt hs.1, hs.2.trans_le hc.2⟩))
  obtain ⟨ξ, hξ, hslope_eq⟩ := hmvt
  have hξ_pos : 0 < W' ξ := hW'_pos ξ ⟨ha_mem.1.trans hξ.1, hξ.2⟩
  rw [show W c = 0 from hzero, zero_sub] at hslope_eq
  have hWa_pos : 0 < W a := hpos a ha_ico
  have : -W a / (c - a) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hWa_pos) (sub_pos.mpr ha_mem.2)
  linarith

/-- Any crossing of `W_k` at `c ∈ (0, 1)` with `W_k'(c) < 0` keeps `W_k < 0` on `(c, 1]`. -/
theorem shootW_neg_of_deriv_neg {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k c : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α)
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hzero : shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k c = 0)
    (hderiv_neg : shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k c < 0) :
    ∀ x ∈ Ioc c 1, shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x < 0 := by
  let W := shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k
  let W' := shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k
  intro x hx
  by_contra hcon
  push Not at hcon
  have hsub_icc : Icc c x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc.1.le hx.2
  have hd_c : HasDerivAt W (W' c) c :=
    hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hc
  have htend_c : Tendsto (slope W c) (𝓝[>] c) (𝓝 (W' c)) :=
    hd_c.tendsto_slope.mono_left (nhdsWithin_mono c fun _ ht ↦ ne_of_gt ht)
  have hW_lt : ∃ δ₁ ∈ Ioo c x, W δ₁ < 0 := by
    have hev1 : ∀ᶠ t in 𝓝[>] c, slope W c t < 0 := htend_c (Iio_mem_nhds hderiv_neg)
    have hev2 : ∀ᶠ t in 𝓝[>] c, t ∈ Ioo c x := Ioo_mem_nhdsGT hx.1
    obtain ⟨δ₁, hδ₁_slope, hδ₁_ioo⟩ := (hev1.and hev2).exists
    refine ⟨δ₁, hδ₁_ioo, ?_⟩
    rw [slope_def_field, show W c = 0 from hzero, sub_zero] at hδ₁_slope
    exact (div_neg_iff.mp hδ₁_slope).elim
      (fun h ↦ absurd h.2 (not_lt.mpr (sub_pos.mpr hδ₁_ioo.1).le)) (fun h ↦ h.1)
  obtain ⟨δ₁, hδ₁_mem, hδ₁_neg⟩ := hW_lt
  obtain ⟨η, hη_mem, hη_min⟩ := isCompact_Icc.exists_isMinOn ⟨c, ⟨le_rfl, hx.1.le⟩⟩
    ((continuousOn_shootW hγ ha₁_le ha₂ k).mono hsub_icc)
  have hW_η_neg : W η < 0 := (hη_min ⟨hδ₁_mem.1.le, hδ₁_mem.2.le⟩).trans_lt hδ₁_neg
  have hη_ne_c : η ≠ c := fun h ↦ by
    rw [h, show W c = 0 from hzero] at hW_η_neg; exact lt_irrefl _ hW_η_neg
  have hη_ne_x : η ≠ x := fun h ↦ by rw [h] at hW_η_neg; linarith
  have hη_ioo : η ∈ Ioo c x :=
    ⟨lt_of_le_of_ne hη_mem.1 hη_ne_c.symm, lt_of_le_of_ne hη_mem.2 hη_ne_x⟩
  have hη_01 : η ∈ Ioo (0 : ℝ) 1 := ⟨hc.1.trans hη_ioo.1, hη_ioo.2.trans_le hx.2⟩
  have hη_lmin : IsLocalMin W η := hη_min.isLocalMin (Icc_mem_nhds hη_ioo.1 hη_ioo.2)
  have hW'_η : W' η = 0 := hη_lmin.hasDerivAt_eq_zero
    (hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hη_01)
  have hd2 := hasDerivAt_shootWDeriv (C_L := C_L) (k := k) hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
    hη_01
  have hd2_val : (2 / σ ^ 2) * (γ * (1 - η) ^ (1 / (γ - 1)) * extF γ (W η) -
      (γ - 1) * (1 - η) ^ (γ / (γ - 1)) * extFDeriv γ (W η) * W' η +
      δ * η * W' η - extGDeriv a₀ a₁ a₂ cᵥ p₀ η + (α + δ) * W η) =
      (2 / σ ^ 2) * (-extGDeriv a₀ a₁ a₂ cᵥ p₀ η + (α + δ) * W η) := by
    rw [extF_of_neg hW_η_neg, extFDeriv_of_neg hW_η_neg, hW'_η]; ring
  dsimp only [W, W'] at hd2_val
  rw [hd2_val] at hd2
  have hd2_neg : (2 / σ ^ 2) * (-extGDeriv a₀ a₁ a₂ cᵥ p₀ η + (α + δ) * W η) < 0 := by
    have hσ2 : 0 < 2 / σ ^ 2 := div_pos zero_lt_two (sq_pos_iff.mpr hσ)
    have hG' : 0 < extGDeriv a₀ a₁ a₂ cᵥ p₀ η :=
      extGDeriv_pos_of_le_one ha₀ ha₁_le ha₂ hcᵥ hp₀ (Ioo_subset_Ioc_self hη_01)
    have hW_neg : W η < 0 := hW_η_neg
    refine mul_neg_of_pos_of_neg hσ2 ?_
    nlinarith
  have hev_neg : ∃ ε > 0, η + ε ≤ x ∧ ∀ s ∈ Ioo η (η + ε), W' s < 0 := by
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp
      (hd2.tendsto_slope (Iio_mem_nhds hd2_neg))
    refine ⟨min ((x - η) / 2) (ε / 2), lt_min (half_pos (sub_pos.mpr hη_ioo.2)) (half_pos hε_pos),
      by linarith [min_le_left ((x - η) / 2) (ε / 2), hη_ioo.2], fun s hs ↦ ?_⟩
    have hs_dist : dist s η < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      linarith [hs.2, min_le_right ((x - η) / 2) (ε / 2), hε_pos]
    have hsl := hε ⟨hs_dist, hs.1.ne'⟩
    change slope W' η s < 0 at hsl
    rw [slope_def_field, hW'_η, sub_zero] at hsl
    exact neg_of_mul_neg_left (by simpa [div_eq_mul_inv] using hsl)
      (inv_pos.mpr (sub_pos.mpr hs.1)).le
  obtain ⟨ε, hε_pos, hηe_le, hW'_lt⟩ := hev_neg
  let b := η + ε / 2
  have hb_mem : b ∈ Ioo η (η + ε) := ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have hb_icc : Icc η b ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc hη_01.1.le (by linarith [hb_mem.2, hηe_le, hx.2])
  obtain ⟨ξ, hξ, hslope_eq⟩ := exists_hasDerivAt_eq_slope W W' hb_mem.1
    ((continuousOn_shootW hγ ha₁_le ha₂ k).mono hb_icc)
    (fun s hs ↦ hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
      ⟨hη_01.1.trans hs.1, hs.2.trans_le (by linarith [hb_mem.2, hηe_le, hx.2])⟩)
  have hξ_neg : W' ξ < 0 := hW'_lt ξ ⟨hξ.1, hξ.2.trans hb_mem.2⟩
  have hWb_lt : W b < W η := by
    have : (W b - W η) / (b - η) < 0 := hslope_eq ▸ hξ_neg
    linarith [(div_neg_iff.mp this).elim
      (fun h ↦ absurd h.2 (not_lt.mpr (sub_pos.mpr hb_mem.1).le)) (fun h ↦ h.1)]
  have hWb_ge : W η ≤ W b := hη_min ⟨hη_ioo.1.le.trans hb_mem.1.le, by linarith [hb_mem.2, hηe_le]⟩
  linarith

/-- Strict negativity after the first axis crossing `c ∈ (0, 1)`. -/
theorem shootW_neg_after_zero {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k c : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α)
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hpos : ∀ s ∈ Ico (0 : ℝ) c, 0 < shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k s)
    (hzero : shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k c = 0) :
    ∀ x ∈ Ioc c 1, shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x < 0 :=
  shootW_neg_of_deriv_neg hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hc hzero
    (shootW_nontangential_zero hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
      (Ioo_subset_Ioc_self hc) hpos hzero)

/-- Remark (`remark: p_0 < c_v`): when `0 < p₀ < cᵥ`, `a₂ > 0`, `a₁ ≤ 1`, the threshold
`ξ₀ = a₂ (cᵥ - p₀) / ((a₂ + 1) cᵥ)` lies in `(0, 1)` and determines the sign of `extGDeriv`. -/
theorem predatory_pricing_critical_point {a₀ a₁ a₂ cᵥ p₀ : ℝ}
    (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 < a₂) (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < cᵥ) :
    let ξ₀ : ℝ := a₂ * (cᵥ - p₀) / ((a₂ + 1) * cᵥ)
    ξ₀ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ ξ : ℝ, 0 < ξ →
        ((ξ₀ < ξ → 0 < extGDeriv a₀ a₁ a₂ cᵥ p₀ ξ) ∧
         (ξ < ξ₀ → extGDeriv a₀ a₁ a₂ cᵥ p₀ ξ < 0) ∧
         (ξ = ξ₀ → extGDeriv a₀ a₁ a₂ cᵥ p₀ ξ = 0)) := by
  intro ξ₀
  have hcᵥ_pos : 0 < cᵥ := hp₀_pos.trans hp₀_lt
  have hden_pos : 0 < (a₂ + 1) * cᵥ := mul_pos (by linarith) hcᵥ_pos
  have hξ₀_pos : 0 < ξ₀ := div_pos (mul_pos ha₂ (sub_pos.mpr hp₀_lt)) hden_pos
  have hξ₀_lt_one : ξ₀ < 1 := by
    rw [div_lt_one hden_pos]
    nlinarith
  refine ⟨⟨hξ₀_pos, hξ₀_lt_one⟩, fun ξ hξ_pos ↦ ?_⟩
  rw [extGDeriv_of_le_one ha₁_le]
  have hpre_pos : 0 < a₀ * p₀ ^ (-a₁) * ξ ^ a₂ :=
    mul_pos (mul_pos ha₀ (Real.rpow_pos_of_pos hp₀_pos _)) (Real.rpow_pos_of_pos hξ_pos _)
  have hid : cᵥ + a₂ * ξ⁻¹ * (p₀ - cᵥ * (1 - ξ)) =
      (a₂ + 1) * cᵥ * (ξ - ξ₀) * ξ⁻¹ := by
    dsimp only [ξ₀]
    have hξ_ne : ξ ≠ 0 := hξ_pos.ne'
    have hden_ne : (a₂ + 1) * cᵥ ≠ 0 := hden_pos.ne'
    field_simp [hξ_ne, hden_ne]; ring
  rw [hid]
  refine ⟨fun hlt ↦ mul_pos hpre_pos (mul_pos (mul_pos hden_pos (sub_pos.mpr hlt))
      (inv_pos.mpr hξ_pos)),
    fun hgt ↦ mul_neg_of_pos_of_neg hpre_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hden_pos (sub_neg.mpr hgt)) (inv_pos.mpr hξ_pos)),
    fun heq ↦ by rw [heq, sub_self, mul_zero, zero_mul, mul_zero]⟩

/-- Strong small-`k` negativity: for `k` sufficiently negative, `W_k' < 0` on `[0, 1]` and
`W_k(1) < 0` (valid for all `C_L : ℝ`). -/
theorem shoot_small_k_neg_one {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) :
    ∃ k₁ : ℝ, k₁ < 0 ∧ ∀ k < k₁,
      StrictAntiOn (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k) (Icc 0 1) ∧
        shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 1 ≤ -1 := by
  let B : ℝ := (α + δ) * max C_L 0 + (γ - 1) * extF γ C_L + (σ ^ 2 / 2) * (max C_L 0 + 1)
  let k₁ : ℝ := -(2 / σ ^ 2) * B - 1
  have hB_nn : 0 ≤ B := add_nonneg
    (add_nonneg (mul_nonneg (add_nonneg hα.le hδ) (le_max_right _ _))
      (mul_nonneg (sub_pos.mpr hγ).le (extF_nonneg γ _)))
    (mul_nonneg (div_nonneg (sq_nonneg σ) zero_le_two) (by linarith [le_max_right C_L 0]))
  have hk₁_neg : k₁ < 0 := by
    have h2σ : 0 < 2 / σ ^ 2 := div_pos zero_lt_two (sq_pos_iff.mpr hσ)
    dsimp only [k₁]; nlinarith
  refine ⟨k₁, hk₁_neg, fun k hk ↦ ?_⟩
  let W := shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k
  let W' := shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k
  have hk_bound : (σ ^ 2 / 2) * k + B < 0 := by
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    have hk_lt : k < -(2 / σ ^ 2) * B := by linarith
    have hmul := mul_lt_mul_of_pos_left hk_lt (div_pos (sq_pos_iff.mpr hσ) zero_lt_two)
    rw [show (σ ^ 2 / 2) * (-(2 / σ ^ 2) * B) = -B by field_simp [hσ2]] at hmul
    linarith
  have hW'_bound : ∀ x ∈ Icc (0 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) x, W s ≤ C_L) → W' x < -(max C_L 0 + 1) := by
    intro x hx hle
    have hint := shootW_integral_eq (σ := σ) (γ := γ) (δ := δ) (a₀ := a₀) (a₁ := a₁) (a₂ := a₂)
      (cᵥ := cᵥ) (α := α) (C_L := C_L) (p₀ := p₀) (k := k) hσ hγ ha₁_le ha₂ hx
    have hint_le : ∫ s in (0 : ℝ)..x, W s ≤ max C_L 0 := by
      have hi1 : IntervalIntegrable W volume 0 x := ((continuousOn_shootW hγ ha₁_le ha₂ k).mono
        (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun _ : ℝ ↦ max C_L 0) volume 0 x :=
        intervalIntegrable_const
      calc
        ∫ s in (0 : ℝ)..x, W s ≤ ∫ _ in (0 : ℝ)..x, max C_L 0 :=
            intervalIntegral.integral_mono_on hx.1 hi1 hi2 fun s hs ↦
              (hle s hs).trans (le_max_left _ _)
        _ = x * max C_L 0 := by simp
        _ ≤ 1 * max C_L 0 := mul_le_mul_of_nonneg_right hx.2 (le_max_right _ _)
        _ = max C_L 0 := one_mul _
    have hF_nn : 0 ≤ (γ - 1) * (1 - x) ^ (γ / (γ - 1)) * extF γ (W x) :=
      mul_nonneg (mul_nonneg (sub_pos.mpr hγ).le
        (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)) (extF_nonneg γ _)
    have hG_nn : 0 ≤ extG a₀ a₁ a₂ cᵥ p₀ x :=
      extG_nonneg_of_le_one ha₀.le ha₁_le hcᵥ.le hp₀ hx
    have hδ_le : δ * x * W x ≤ δ * max C_L 0 := by
      calc
        δ * x * W x ≤ δ * x * max C_L 0 :=
            mul_le_mul_of_nonneg_left ((hle x ⟨hx.1, le_rfl⟩).trans (le_max_left _ _))
              (mul_nonneg hδ hx.1)
        _ ≤ δ * 1 * max C_L 0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 hδ) (le_max_right _ _)
        _ = δ * max C_L 0 := by rw [mul_one]
    have hinit : α * shootInitY σ γ α C_L k = (σ ^ 2 / 2) * k + (γ - 1) * extF γ C_L := by
      rw [shootInitY_def]; field_simp [hα.ne']
    rw [hinit] at hint
    have hσW' : (σ ^ 2 / 2) * W' x < -(σ ^ 2 / 2) * (max C_L 0 + 1) := by
      dsimp only [W, W'] at hint_le hF_nn hδ_le
      have h1 : (σ ^ 2 / 2) * W' x ≤ α * max C_L 0 + (σ ^ 2 / 2) * k + (γ - 1) * extF γ C_L +
          δ * max C_L 0 := by dsimp only [W, W']; nlinarith
      dsimp only [B] at hk_bound
      linarith
    have hσ2_pos : 0 < σ ^ 2 / 2 := div_pos (sq_pos_iff.mpr hσ) zero_lt_two
    nlinarith
  have hT_empty : ¬ ∃ x ∈ Icc (0 : ℝ) 1, 0 ≤ W' x := by
    rintro ⟨x₀, hx₀, hx₀_nn⟩
    let T : Set ℝ := {x ∈ Icc 0 1 | 0 ≤ W' x}
    have hT_ne : T.Nonempty := ⟨x₀, hx₀, hx₀_nn⟩
    have hT_closed : IsClosed T :=
      (continuousOn_shootWDeriv hγ ha₁_le ha₂ k).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hT_bdd : BddBelow T := ⟨0, fun _ hx ↦ hx.1.1⟩
    let t₀ : ℝ := sInf T
    have ht₀_mem : t₀ ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
    have ht₀_pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ ?_
      have := ht₀_mem.2
      rw [← h0, show W' 0 = k from shootWDeriv_zero hσ ha₁_le ha₂ hα k] at this
      linarith [hk.trans hk₁_neg]
    have hW'_neg_before : ∀ s ∈ Ioo (0 : ℝ) t₀, W' s < 0 := fun s hs ↦ by
      by_contra hs_nn
      push Not at hs_nn
      exact (csInf_le hT_bdd ⟨⟨hs.1.le, hs.2.le.trans ht₀_mem.1.2⟩, hs_nn⟩).not_gt hs.2
    have hW_anti : AntitoneOn W (Icc 0 t₀) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀)
        ((continuousOn_shootW hγ ha₁_le ha₂ k).mono (Icc_subset_Icc_right ht₀_mem.1.2))
        (fun s hs ↦ (hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
          ⟨(interior_Icc (a := (0 : ℝ)) (b := t₀) ▸ hs).1,
            (interior_Icc (a := (0 : ℝ)) (b := t₀) ▸ hs).2.trans_le ht₀_mem.1.2⟩)
            |>.differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          have hs' := interior_Icc (a := (0 : ℝ)) (b := t₀) ▸ hs
          rw [(hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
            ⟨hs'.1, hs'.2.trans_le ht₀_mem.1.2⟩).deriv]
          exact (hW'_neg_before s hs').le
    have hle_t₀ : ∀ s ∈ Icc (0 : ℝ) t₀, W s ≤ C_L := fun s hs ↦
      (hW_anti ⟨le_rfl, ht₀_pos.le⟩ hs hs.1).trans (by simp [W])
    have := hW'_bound t₀ ht₀_mem.1 hle_t₀
    have hnn := ht₀_mem.2
    linarith [le_max_right C_L 0]
  have hW'_all_neg : ∀ x ∈ Ioo (0 : ℝ) 1, W' x < 0 := fun x hx ↦ by
    by_contra h
    push Not at h
    exact hT_empty ⟨x, Ioo_subset_Icc_self hx, h⟩
  have hanti : StrictAntiOn W (Icc 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1) (continuousOn_shootW hγ ha₁_le ha₂ k)
      fun x hx ↦ by
        have hx' := interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hx
        rw [(hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hx').deriv]
        exact hW'_all_neg x hx'
  have hle_all : ∀ s ∈ Icc (0 : ℝ) 1, W s ≤ C_L := fun s hs ↦
    (hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1).trans (by simp [W])
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope W W' zero_lt_one
    (continuousOn_shootW hγ ha₁_le ha₂ k)
    (fun s hs ↦ hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hs)
  have hW'_ξ := hW'_bound ξ (Ioo_subset_Icc_self hξ)
    (fun s hs ↦ hle_all s ⟨hs.1, hs.2.trans hξ.2.le⟩)
  rw [show W 0 = C_L from shootW_zero _ _ _ _ _ _ _ _ _ _ k, sub_zero] at hslope
  refine ⟨hanti, ?_⟩
  change W 1 ≤ -1
  linarith [le_max_left C_L 0, le_max_right C_L 0]

/-- Lemma (`lemma: small k`): when `0 < C_L`, for `k < k₁`, `W_k` strictly crosses zero at some
`c ∈ (0, 1)` with `W_k > 0` on `[0, c)` and `W_k(1) < 0`. -/
theorem shoot_small_k {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 < C_L) :
    ∃ k₁ : ℝ, k₁ < 0 ∧ ∀ k < k₁,
      shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 1 < 0 ∧
        ∃ c ∈ Ioo (0 : ℝ) 1,
          (∀ s ∈ Ico (0 : ℝ) c, 0 < shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k s) ∧
          shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k c = 0 := by
  obtain ⟨k₁, hk₁, hsmall⟩ := shoot_small_k_neg_one (C_L := C_L)
    hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
  refine ⟨k₁, hk₁, fun k hk ↦ ?_⟩
  obtain ⟨hanti, h1⟩ := hsmall k hk
  let W := shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hW0 : W 0 = C_L := shootW_zero _ _ _ _ _ _ _ _ _ _ k
  have hzero_mem : (0 : ℝ) ∈ Icc (W 1) (W 0) := ⟨by linarith, by linarith⟩
  have hivt := (intermediate_value_Icc' zero_le_one
    (continuousOn_shootW hγ ha₁_le ha₂ k)) hzero_mem
  obtain ⟨c, hc_icc, hc_eq⟩ := hivt
  have hc_ne0 : c ≠ 0 := fun h ↦ by rw [h] at hc_eq; change W 0 = 0 at hc_eq; linarith
  have hc_ne1 : c ≠ 1 := fun h ↦ by rw [h] at hc_eq; change W 1 = 0 at hc_eq; linarith
  have hc_ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hc_icc.1 hc_ne0.symm,
    lt_of_le_of_ne hc_icc.2 hc_ne1⟩
  refine ⟨by linarith, c, hc_ioo, fun s hs ↦ ?_, hc_eq⟩
  rw [← hc_eq]
  exact hanti ⟨hs.1, hs.2.le.trans hc_icc.2⟩ hc_icc hs.2

/-- Repaired **Large-`k` Lemma** (`lemma: large k`): for `0 ≤ C_L` and
`k > (2 / σ^2) * (a₀ * p₀^(1 - a₁))`, we have `C_L < W_k(x)` for all `x ∈ (0, 1]`
(and in particular `0 < W_k(1)`). -/
theorem shoot_large_k {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 ≤ C_L) :
    ∃ k₂ : ℝ, 0 < k₂ ∧ ∀ k > k₂,
      (∀ x ∈ Ioc (0 : ℝ) 1, C_L < shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x) ∧
        0 < shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 1 := by
  have hp₀_pos : 0 < p₀ := hcᵥ.trans_le hp₀
  let k₂ : ℝ := (2 / σ ^ 2) * (a₀ * p₀ ^ (1 - a₁))
  have hk₂_pos : 0 < k₂ :=
    mul_pos (div_pos zero_lt_two (sq_pos_iff.mpr hσ)) (mul_pos ha₀ (Real.rpow_pos_of_pos hp₀_pos _))
  refine ⟨k₂, hk₂_pos, fun k hk ↦ ?_⟩
  let W := shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k
  let W' := shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k
  have hk_pos : 0 < k := hk₂_pos.trans hk
  have hgt : ∀ x ∈ Ioc (0 : ℝ) 1, C_L < W x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₀, hx₀, hx₀_le⟩ := hcon
    have hW'_cont0 : ContinuousWithinAt W' (Icc 0 1) 0 :=
      (continuousOn_shootWDeriv hγ ha₁_le ha₂ k) 0 ⟨le_rfl, zero_le_one⟩
    have hpos_near0 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, 0 < W' t :=
      hW'_cont0.eventually (Ioi_mem_nhds (by
        rw [show W' 0 = k from shootWDeriv_zero hσ ha₁_le ha₂ hα k]; exact hk_pos))
    obtain ⟨η, hη_pos, hη_mem⟩ := Metric.mem_nhdsWithin_iff.mp hpos_near0
    let δ₀ : ℝ := min (1 / 2) (η / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (half_pos hη_pos)
    have hδ₀_le : δ₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hW_gt_near0 : ∀ t ∈ Ioc (0 : ℝ) δ₀, C_L < W t := by
      intro t ht
      have hsub_icc : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (ht.2.trans hδ₀_le)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope W W' ht.1
        ((continuousOn_shootW hγ ha₁_le ha₂ k).mono hsub_icc)
        (fun s hs ↦ hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
          ⟨hs.1, hs.2.trans_le (ht.2.trans hδ₀_le)⟩)
      have hc_dist : dist c 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
        exact hc.2.trans_le (ht.2.trans ((min_le_right _ _).trans (half_lt_self hη_pos).le))
      have hWc_pos : 0 < W' c := hη_mem ⟨hc_dist, hsub_icc (Ioo_subset_Icc_self hc)⟩
      rw [show W 0 = C_L from shootW_zero _ _ _ _ _ _ _ _ _ _ k, sub_zero] at hslope
      have : 0 < (W t - C_L) / t := hslope ▸ hWc_pos
      linarith [(div_pos_iff_of_pos_right ht.1).mp this]
    let S : Set ℝ := {x ∈ Icc δ₀ 1 | W x ≤ C_L}
    have hx₀_ge : δ₀ < x₀ := by
      by_contra hlt
      push Not at hlt
      exact absurd (hW_gt_near0 x₀ ⟨hx₀.1, hlt⟩) (not_lt.mpr hx₀_le)
    have hS_ne : S.Nonempty := ⟨x₀, ⟨hx₀_ge.le, hx₀.2⟩, hx₀_le⟩
    have hS_closed : IsClosed S :=
      ((continuousOn_shootW hγ ha₁_le ha₂ k).mono (Icc_subset_Icc_left hδ₀_pos.le))
        |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨δ₀, fun _ hx ↦ hx.1.1⟩
    let a : ℝ := sInf S
    have ha_mem : a ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ha_ioc : a ∈ Ioc (0 : ℝ) 1 := ⟨hδ₀_pos.trans_le ha_mem.1.1, ha_mem.1.2⟩
    have hge_before_a : ∀ s ∈ Ico (0 : ℝ) a, C_L ≤ W s := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp [W]
      · by_cases hs_le_d : s ≤ δ₀
        · exact (hW_gt_near0 s ⟨hs_pos, hs_le_d⟩).le
        · push Not at hs_le_d
          by_contra hs_lt
          push Not at hs_lt
          exact (csInf_le hS_bdd ⟨⟨hs_le_d.le, hs.2.le.trans ha_ioc.2⟩, hs_lt.le⟩).not_gt hs.2
    have hWa_ge : C_L ≤ W a := by
      have htend : ContinuousWithinAt W (Ico 0 a) a :=
        ((continuousOn_shootW hγ ha₁_le ha₂ k) a (Ioc_subset_Icc_self ha_ioc)).mono
          fun t ht ↦ ⟨ht.1, ht.2.le.trans ha_ioc.2⟩
      have : (𝓝[Ico (0 : ℝ) a] a).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ha_ioc.1.ne]
        exact ⟨ha_ioc.1.le, le_rfl⟩
      exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin hge_before_a)
    have hWa_eq : W a = C_L := le_antisymm ha_mem.2 hWa_ge
    have hW'a_nonpos : W' a ≤ 0 := by
      refine hasDerivWithinAt_Ico_slope_nonpos ha_ioc.1
        (hasDerivWithinAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα (Ioc_subset_Icc_self ha_ioc))
        ha_ioc.2 fun t ht ↦ ?_
      have hWa_eq' : shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k a = C_L := hWa_eq
      rw [hWa_eq']; exact hge_before_a t ht
    have heq := shootW_integral_eq (σ := σ) (γ := γ) (δ := δ) (a₀ := a₀) (a₁ := a₁) (a₂ := a₂)
      (cᵥ := cᵥ) (α := α) (C_L := C_L) (p₀ := p₀) (k := k) hσ hγ ha₁_le ha₂
      (Ioc_subset_Icc_self ha_ioc)
    dsimp only [W] at hWa_eq
    rw [hWa_eq] at heq
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..a, W s :=
      intervalIntegral.integral_nonneg ha_ioc.1.le fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact hCL.trans_eq hWa_eq.symm
        · exact hCL.trans (hge_before_a s ⟨hs.1, hlt⟩)
    have hinit : α * shootInitY σ γ α C_L k = (σ ^ 2 / 2) * k + (γ - 1) * extF γ C_L := by
      rw [shootInitY_def]; field_simp [hα.ne']
    have h1a : (1 - a) ^ (γ / (γ - 1)) ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr ha_ioc.2) (by linarith [ha_ioc.1]) (by positivity)
    have hF_le : (γ - 1) * (1 - a) ^ (γ / (γ - 1)) * extF γ C_L ≤ (γ - 1) * extF γ C_L := by
      have h1 : (γ - 1) * (1 - a) ^ (γ / (γ - 1)) ≤ (γ - 1) * 1 :=
        mul_le_mul_of_nonneg_left h1a (sub_pos.mpr hγ).le
      rw [mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (extF_nonneg γ C_L)
    have hG_le : extG a₀ a₁ a₂ cᵥ p₀ a ≤ a₀ * p₀ ^ (1 - a₁) :=
      extG_le_of_le_one ha₀.le ha₁_le ha₂.le hcᵥ.le hp₀_pos (Ioc_subset_Icc_self ha_ioc)
    have hδ_nn : 0 ≤ δ * a * C_L := mul_nonneg (mul_nonneg hδ ha_ioc.1.le) hCL
    have hσW'_le : (σ ^ 2 / 2) * W' a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg σ) zero_le_two) hW'a_nonpos
    have hσk_gt : a₀ * p₀ ^ (1 - a₁) < (σ ^ 2 / 2) * k := by
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
      have hmul := mul_lt_mul_of_pos_left hk (div_pos (sq_pos_iff.mpr hσ) zero_lt_two)
      dsimp only [k₂] at hmul
      rwa [show (σ ^ 2 / 2) * ((2 / σ ^ 2) * (a₀ * p₀ ^ (1 - a₁))) = a₀ * p₀ ^ (1 - a₁) by
        field_simp [hσ2]] at hmul
    rw [hinit] at heq
    dsimp only [W, W'] at hint_nn hσW'_le
    linarith [mul_nonneg hα.le hint_nn]
  exact ⟨hgt, hCL.trans_lt (hgt 1 ⟨zero_lt_one, le_rfl⟩)⟩

end ShootingBounds

end Papers.arxiv_2604_01402
