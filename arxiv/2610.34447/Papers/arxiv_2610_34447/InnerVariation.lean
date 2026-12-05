module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marius Müller, "An Alt-Caffarelli problem for elastic graphs", arXiv:2610.34447,
https://arxiv.org/abs/2610.34447. Original paper copyright (c) 2026 Marius Müller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2610_34447.RadonMeasure

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inner-Variation Identity (`arXiv:2610.34447`, §3.1)

This module formalizes Lemma 3.6 of Marius Müller, *An Alt-Caffarelli problem for elastic graphs*
(`arXiv:2610.34447`), proved entirely under standard Lean axioms:

* **Lemma 3.6:** inner-variation identity
  `∫_{{u=0}} u' η dμ = -θ ∫_{{u>0}} η' dx` for every test function `η ∈ C_0^∞(0, 1)`
  (`integral_derivFun_mul_radonMeasure_eq`).

## Source correspondence

* `AltCaffarelliElastica.tex`, §3.1:
  * Lemma 3.6 (lines 653–689): `integral_derivFun_mul_radonMeasure_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2610_34447

private lemma hasDerivWithinAt_valFun_Icc' (u : W22Unit) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {x : ℝ} (hx : x ∈ Icc a b) : HasDerivWithinAt (valFun u) (derivFun u x) (Icc a b) x := by
  have hftc : ∀ y ∈ Icc a b, valFun u y = valFun u a + ∫ r in a..y, derivFun u r := fun y hy ↦ by
    have hsub := integral_derivFun_eq_sub u
      ⟨ha, (hx.1.trans hx.2).trans hb⟩ ⟨ha.trans hy.1, hy.2.trans hb⟩
    linarith
  have hd := (intervalIntegral.integral_hasDerivAt_right
    ((continuous_derivFun u).intervalIntegrable a x)
    ((continuous_derivFun u).stronglyMeasurableAtFilter volume (𝓝 x))
    (continuous_derivFun u).continuousAt).const_add (valFun u a)
  exact hd.hasDerivWithinAt.congr hftc (hftc x hx)

private lemma intervalIntegrable_of_bounded' {f : ℝ → ℝ} {M : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)))
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ M) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact (MemLp.of_bound hf M ((ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun x hx ↦ hb x (Ioo_subset_Icc_self hx)))).integrable le_top

private lemma integral_sub_of_ftc0' {f f' : ℝ → ℝ} (hint : IntervalIntegrable f' volume 0 1)
    (hftc : ∀ x ∈ Icc (0 : ℝ) 1, f x - f 0 = ∫ t in (0 : ℝ)..x, f' t)
    {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    f q - f p = ∫ t in p..q, f' t := by
  have h0p : IntervalIntegrable f' volume 0 p := hint.mono_set (by
    rw [uIcc_of_le hp.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hp.2)
  have hpq : IntervalIntegrable f' volume p q := hint.mono_set (by
    rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hp hq)
  linarith [hftc p hp, hftc q hq, intervalIntegral.integral_add_adjacent_intervals h0p hpq]

private lemma norm_mul_le_max {a b M₁ M₂ : ℝ} (ha : ‖a‖ ≤ M₁) (hb : ‖b‖ ≤ M₂) :
    ‖a * b‖ ≤ max M₁ 0 * max M₂ 0 := by
  rw [norm_mul]
  exact mul_le_mul (ha.trans (le_max_left _ _)) (hb.trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

private lemma mem_Ioo_of_union3' {a x : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hx : x ∈ Ioo (0 : ℝ) a ∪ Ioo a (1 - a) ∪ Ioo (1 - a) 1) : x ∈ Ioo (0 : ℝ) 1 := by
  rcases hx with (h | h) | h
  · exact ⟨h.1, by linarith [h.2, ha.2]⟩
  · exact ⟨by linarith [h.1, ha.1], by linarith [h.2, ha.1]⟩
  · exact ⟨by linarith [h.1, ha.2], h.2⟩

private lemma tendsto_L2_real_of_rep_bound
    {F : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    {G : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ}
    (hF_rep : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (F t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f t)
    (hG_rep : (G : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g)
    (hbnd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |f t x - g x| ≤ C)
    (hlim : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun t ↦ f t x - g x) (𝓝[≠] (0 : ℝ)) (𝓝 0)) :
    Tendsto F (𝓝[≠] (0 : ℝ)) (𝓝 G) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t ↦ ‖F t - G‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hdom : Tendsto (fun t ↦ ∫ x in Ioo (0 : ℝ) 1, (f t x - g x) ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (∫ _ in Ioo (0 : ℝ) 1, (0 : ℝ))) :=
      tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C ^ 2)
        (by filter_upwards [hF_rep] with t ht
            exact (((Lp.aestronglyMeasurable (F t)).congr ht).sub
              ((Lp.aestronglyMeasurable G).congr hG_rep)).pow 2)
        (by filter_upwards [hbnd] with t ht; filter_upwards [ht] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
        (integrableOn_const (by simp))
        (by filter_upwards [hlim] with x hx using by simpa using hx.pow 2)
    rw [integral_zero] at hdom
    refine hdom.congr' (by
      filter_upwards [hF_rep] with t ht
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F t) G, ht, hG_rep] with x hs hfx hgx
      rw [hs]; change (f t x - g x) ^ 2 = (F t x - G x) * (F t x - G x); rw [hfx, hgx, sq])
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simp only [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

private lemma opNorm_real_clm (T : ℝ →L[ℝ] ℝ) : ‖T‖ = ‖T 1‖ :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun x ↦ by
    have h : T x = x • T 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h, norm_smul, mul_comm]) (by simpa using T.le_opNorm (1 : ℝ))

private lemma tendsto_W22Unit_of_components {v : ℝ → W22Unit} {ψ : W22Unit}
    (h0 : Tendsto (fun t ↦ TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 (v t)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 ψ))))
    (h1 : Tendsto (fun t ↦ TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (v t)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ψ))))
    (h2 : Tendsto (fun t ↦ deriv2Lp (v t)) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv2Lp ψ))) :
    Tendsto v (𝓝[≠] (0 : ℝ)) (𝓝 ψ) := by
  rw [TauCeti.Wkp.tendsto_iff_lowerOrder_iteratedGradient 1]
  refine ⟨(TauCeti.W1p.tendsto_iff_value_gradient).2 ⟨h0, h1⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at h2 ⊢
  refine h2.congr fun t ↦ ?_
  rw [Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [Lp.coeFn_sub (deriv2Lp (v t)) (deriv2Lp ψ),
    Lp.coeFn_sub (TauCeti.Wkp.iteratedGradient 1 (v t)) (TauCeti.Wkp.iteratedGradient 1 ψ),
    deriv2Lp_ae_eq_iteratedGradient (v t), deriv2Lp_ae_eq_iteratedGradient ψ] with x hs1 hs2 hv hψ
  rw [hs1, hs2]
  change ‖deriv2Lp (v t) x - deriv2Lp ψ x‖ =
    ‖TauCeti.Wkp.iteratedGradient 1 (v t) x - TauCeti.Wkp.iteratedGradient 1 ψ x‖
  rw [opNorm_real_clm, sub_apply, hv, hψ]

private lemma abs_inv_mul_sub_le {t c L M d : ℝ} (ht0 : t ≠ 0) (hL : 0 ≤ L) (hc : |c| ≤ M)
    (hd : |d| ≤ L * |t * c|) : |t⁻¹ * d| ≤ L * M := by
  rw [abs_mul, abs_inv]
  calc |t|⁻¹ * |d| ≤ |t|⁻¹ * (L * |t * c|) :=
        mul_le_mul_of_nonneg_left hd (inv_nonneg.2 (abs_nonneg _))
    _ = L * |c| := by rw [abs_mul]; field_simp [abs_ne_zero.2 ht0]
    _ ≤ L * M := mul_le_mul_of_nonneg_left hc hL

private lemma pos_set_eq_union_two_zeros {f : ℝ → ℝ} {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) (1 / 2))
    (hb0 : f b = 0) (h1b0 : f (1 - b) = 0)
    (hpos : ∀ x ∈ Ioo (0 : ℝ) b ∪ Ioo (1 - b) 1, 0 < f x)
    (hneg : ∀ x ∈ Ioo b (1 - b), f x < 0) :
    {x ∈ Ioo (0 : ℝ) 1 | 0 < f x} = Ioo 0 b ∪ Ioo (1 - b) 1 := by
  ext x; simp only [mem_ofPred_eq, mem_union, mem_Ioo]
  refine ⟨fun ⟨hxI, hp⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_trichotomy x b with h1 | rfl | h1
    · exact Or.inl ⟨hxI.1, h1⟩
    · linarith
    · rcases lt_trichotomy x (1 - b) with h2 | rfl | h2
      · linarith [hneg x ⟨h1, h2⟩]
      · linarith
      · exact Or.inr ⟨h2, hxI.2⟩
  · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨⟨h0, by linarith [hb.2]⟩, hpos x (Or.inl ⟨h0, h1⟩)⟩
    · exact ⟨⟨by linarith [hb.2], h1⟩, hpos x (Or.inr ⟨h0, h1⟩)⟩

private lemma inner_variation_free_boundary_cond {θ h a C₁ : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a})
    (hpos_outer : ∀ x ∈ Ioo (0 : ℝ) a ∪ Ioo (1 - a) 1, 0 < valFun u x)
    (hneg_mid : ∀ x ∈ Ioo a (1 - a), valFun u x < 0)
    (hDB_eq : ∀ φ : W22Unit, valFun φ 0 = 0 → valFun φ 1 = 0 →
      bendingDeriv u φ = -2 * C₁ * (valFun φ a + valFun φ (1 - a))) :
    2 * C₁ * derivFun u a = -θ := by
  have hsym := hmin.1.1
  have hhd_du := hasDerivWithinAt_derivFun_of_isMinimizer hθ hh hmin
  have hd2_ae := deriv2Lp_ae_eq_deriv2Cont_of_isMinimizer hθ hh hmin
  obtain ⟨d3, hd2_d3, hd3_meas, Md, hd3_bnd⟩ := exists_deriv3_of_two_zeros hθ hh hmin ha hZ
  have hd2_cont := continuousOn_deriv2Cont_of_isMinimizer hθ hh hmin
  obtain ⟨K₂, hK₂⟩ := lipschitzOnWith_deriv2Cont_of_isMinimizer hθ hh hmin
  let ε₀ : ℝ := min (a / 2) ((1 - 2 * a) / 2)
  have hε₀ : 0 < ε₀ := lt_min (half_pos ha.1) (by linarith [ha.2])
  obtain ⟨χ, hχ_smooth, _, hχ_one, _, hχ_far, hχ_ge, _, _, _⟩ :=
    exists_local_bump_at_a ha hε₀ le_rfl
  let ηt : ℝ → ℝ := fun x ↦ (χ x - χ (1 - x)) / 2
  have hηt_smooth : ContDiff ℝ ∞ ηt :=
    (hχ_smooth.sub (hχ_smooth.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hηt_1 : ContDiff ℝ 1 (deriv ηt) :=
    (contDiff_succ_iff_deriv.mp (hηt_smooth.of_le (by simp))).2.2
  have hηt_2_cont : Continuous (deriv (deriv ηt)) := hηt_1.continuous_deriv le_rfl
  have hηt_sym : ∀ x, ηt (1 - x) = -ηt x := fun x ↦ by dsimp only [ηt]; rw [sub_sub_cancel]; ring
  have hfar : ∀ x, x ∉ Ioo (0 : ℝ) 1 → ε₀ / 2 < |x - a| := fun x hx ↦ by
    rcases not_and_or.1 hx with h0 | h1 <;> push Not at *
    · rw [abs_of_nonpos (by linarith [ha.1])]; linarith [min_le_left (a / 2) ((1 - 2 * a) / 2)]
    · rw [abs_of_pos (by linarith [ha.2])]
      linarith [min_le_left (a / 2) ((1 - 2 * a) / 2), ha.1, ha.2]
  have hηt_zero_out : ∀ x, x ∉ Ioo (0 : ℝ) 1 → ηt x = 0 ∧ deriv ηt x = 0 := fun x hx ↦ by
    have hev : ηt =ᶠ[𝓝 x] 0 := by
      have h1x : 1 - x ∉ Ioo (0 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
      filter_upwards [hχ_far x (hfar x hx),
        (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
          (hχ_far (1 - x) (hfar (1 - x) h1x))] with y hy1 hy2
      have h1 : χ y = 0 := hy1; have h2 : χ (1 - y) = 0 := hy2; simp [ηt, h1, h2]
    exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq]; simp⟩
  have hηt_0 : ηt 0 = 0 := (hηt_zero_out 0 (by simp)).1
  have hηt_1_val : ηt 1 = 0 := (hηt_zero_out 1 (by simp)).1
  have hηt_near_a : ∀ x, |x - a| ≤ ε₀ / 4 → ηt x = 1 / 2 := fun x hx ↦ by
    have h2 : χ (1 - x) = 0 := hχ_ge (1 - x) (by
      have : 2 * ε₀ ≤ 1 - 2 * a := by linarith [min_le_right (a / 2) ((1 - 2 * a) / 2)]
      rw [abs_of_nonneg (by linarith [(abs_le.1 hx).2])]; linarith [(abs_le.1 hx).2])
    dsimp only [ηt]; rw [hχ_one x hx, h2]; ring
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hηt_smooth.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hηt_1.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hηt_2_cont.continuousOn
  obtain ⟨Mu1, hMu1⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuous_derivFun u).continuousOn
  obtain ⟨Mu2, hMu2⟩ := isCompact_Icc.exists_bound_of_continuousOn hd2_cont
  have hM0_all : ∀ x, |ηt x| ≤ max M₀ 0 := fun x ↦ by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · exact (hM₀ x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)
    · rw [(hηt_zero_out x hx).1, abs_zero]; exact le_max_right _ _
  have hM1_all : ∀ x, |deriv ηt x| ≤ max M₁ 0 := fun x ↦ by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · exact (hM₁ x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)
    · rw [(hηt_zero_out x hx).2, abs_zero]; exact le_max_right _ _
  have hdu_at : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (derivFun u) (deriv2Cont u x) x := fun x hx ↦
    (hhd_du x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  -- Build tangent `ψ = u' · ηt ∈ W^{2,2}(0, 1)`.
  let g : ℝ → ℝ := fun x ↦ derivFun u x * ηt x
  let g' : ℝ → ℝ := fun x ↦ deriv2Cont u x * ηt x + derivFun u x * deriv ηt x
  let g'' : ℝ → ℝ := fun x ↦
    d3 x * ηt x + 2 * deriv2Cont u x * deriv ηt x + derivFun u x * deriv (deriv ηt) x
  let Mg : ℝ := max Md 0 * max M₀ 0 + 2 * (max Mu2 0 * max M₁ 0) + max Mu1 0 * max M₂ 0
  have hg''_bnd : ∀ x ∈ Icc (0 : ℝ) 1, ‖g'' x‖ ≤ Mg := fun x hxI ↦ by
    have ht2 : ‖2 * deriv2Cont u x * deriv ηt x‖ ≤ 2 * (max Mu2 0 * max M₁ 0) := by
      rw [mul_assoc, norm_mul, Real.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_mul_le_max (hMu2 x hxI) (hM₁ x hxI)) (by norm_num)
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (norm_mul_le_max (hd3_bnd x hxI) (hM₀ x hxI)) ht2))
      (norm_mul_le_max (hMu1 x hxI) (hM₂ x hxI)))
  have hex_ψ : ∃ ψ : W22Unit, (∀ x ∈ Icc (0 : ℝ) 1, valFun ψ x = g x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, derivFun ψ x = g' x) ∧
      ((deriv2Lp ψ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g'') := by
    have hg'_cont : ContinuousOn g' (Icc (0 : ℝ) 1) :=
      (hd2_cont.mul hηt_smooth.continuous.continuousOn).add
        ((continuous_derivFun u).continuousOn.mul hηt_1.continuous.continuousOn)
    have hg''_meas : AEStronglyMeasurable g'' (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ((hd3_meas.mul hηt_smooth.continuous.aestronglyMeasurable).add
        (((hd2_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).const_mul 2
          |>.mul hηt_1.continuous.aestronglyMeasurable)).add
        ((continuous_derivFun u).aestronglyMeasurable.mul hηt_2_cont.aestronglyMeasurable)
    have hg''_int := intervalIntegrable_of_bounded' hg''_meas hg''_bnd
    have hg'_d : ∀ x ∈ Ioo (0 : ℝ) a ∪ Ioo a (1 - a) ∪ Ioo (1 - a) 1, HasDerivAt g' (g'' x) x :=
      fun x hx ↦ (((hd2_d3 x hx).mul (hηt_smooth.differentiable (by simp) x).hasDerivAt).add
        ((hdu_at x (mem_Ioo_of_union3' ha hx)).mul
          (hηt_1.differentiable one_ne_zero x).hasDerivAt)).congr_deriv
        (by dsimp only [g'']; ring)
    exact exists_w22_of_ftc
      ((continuous_derivFun u).continuousOn.mul hηt_smooth.continuous.continuousOn)
      hg'_cont (fun x hx ↦ (hdu_at x hx).mul (hηt_smooth.differentiable (by simp) x).hasDerivAt)
      hg''_meas ⟨Mg, fun x hx ↦ hg''_bnd x (Ioo_subset_Icc_self hx)⟩
      fun _ hs _ ht ↦ integral_sub_of_ftc0' hg''_int (piecewise_ftc_three ha hg'_cont hg''_int
        (fun t ht ↦ hg'_d t (Or.inl (Or.inl ht))) (fun t ht ↦ hg'_d t (Or.inl (Or.inr ht)))
        (fun t ht ↦ hg'_d t (Or.inr ht))) hs ht
  obtain ⟨ψ, hψ_val, hψ_der, hψ_d2⟩ := hex_ψ
  -- Build inner variation `u_t(x) = u(x + t ηt(x))` for `|t| < δ`.
  let δ : ℝ := min (ε₀ / 2) (1 / (2 * (max M₁ 0 + 1)))
  have hδ : 0 < δ := lt_min (half_pos hε₀) (by positivity)
  let φt : ℝ → ℝ → ℝ := fun t x ↦ x + t * ηt x
  have hφt_deriv : ∀ t x, HasDerivAt (φt t) (1 + t * deriv ηt x) x := fun t x ↦
    (hasDerivAt_id x).fun_add ((hηt_smooth.differentiable (by simp) x).hasDerivAt.const_mul t)
  have hφt_mono : ∀ t, |t| < δ → StrictMono (φt t) := fun t ht ↦
    strictMono_of_deriv_pos fun x ↦ by
      rw [(hφt_deriv t x).deriv]
      have habs : |t * deriv ηt x| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |t| * |deriv ηt x| ≤ (1 / (2 * (max M₁ 0 + 1))) * (max M₁ 0 + 1) :=
              mul_le_mul (ht.le.trans (min_le_right _ _)) ((hM1_all x).trans (by linarith))
                (abs_nonneg _) (by positivity)
          _ = 1 / 2 := by field_simp [show max M₁ 0 + 1 ≠ 0 by positivity]
      linarith [(abs_le.1 habs).1]
  have hφt_0 : ∀ t, φt t 0 = 0 := fun t ↦ by simp [φt, hηt_0]
  have hφt_1 : ∀ t, φt t 1 = 1 := fun t ↦ by simp [φt, hηt_1_val]
  have hφt_sym : ∀ t x, φt t (1 - x) = 1 - φt t x := fun t x ↦ by
    dsimp only [φt]; rw [hηt_sym]; ring
  have hφt_maps : ∀ t, |t| < δ → MapsTo (φt t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun t ht _ hx ↦
    ⟨by rw [← hφt_0 t]; exact (hφt_mono t ht).monotone hx.1,
     by rw [← hφt_1 t]; exact (hφt_mono t ht).monotone hx.2⟩
  have hφt_maps_Ioo : ∀ t, |t| < δ → MapsTo (φt t) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) :=
    fun t ht _ hx ↦
      ⟨by rw [← hφt_0 t]; exact hφt_mono t ht hx.1, by rw [← hφt_1 t]; exact hφt_mono t ht hx.2⟩
  have hex_ut : ∀ t : ℝ, |t| < δ → ∃ ut : W22Unit,
      (∀ x ∈ Icc (0 : ℝ) 1, valFun ut x = valFun u (φt t x)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, derivFun ut x = derivFun u (φt t x) * (1 + t * deriv ηt x)) ∧
      ((deriv2Lp ut : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦
        deriv2Cont u (φt t x) * (1 + t * deriv ηt x) ^ 2 +
          derivFun u (φt t x) * (t * deriv (deriv ηt) x)) := fun t ht ↦ by
    have hφt_cont : Continuous (φt t) :=
      continuous_id.add (continuous_const.mul hηt_smooth.continuous)
    let f' : ℝ → ℝ := fun x ↦ derivFun u (φt t x) * (1 + t * deriv ηt x)
    let f'' : ℝ → ℝ := fun x ↦
      deriv2Cont u (φt t x) * (1 + t * deriv ηt x) ^ 2 +
        derivFun u (φt t x) * (t * deriv (deriv ηt) x)
    have hf'_cont : ContinuousOn f' (Icc (0 : ℝ) 1) :=
      ((continuous_derivFun u).comp hφt_cont).continuousOn.mul
        (continuous_const.add (continuous_const.mul hηt_1.continuous)).continuousOn
    have hf''_cont : ContinuousOn f'' (Icc (0 : ℝ) 1) :=
      ((hd2_cont.comp hφt_cont.continuousOn (hφt_maps t ht)).mul
        ((continuous_const.add (continuous_const.mul hηt_1.continuous)).pow 2).continuousOn).add
        (((continuous_derivFun u).comp hφt_cont).continuousOn.mul
          (continuous_const.mul hηt_2_cont).continuousOn)
    obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf''_cont
    have hd_f' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f' (f'' x) x := fun x hx ↦
      (((hdu_at _ (hφt_maps_Ioo t ht hx)).comp x (hφt_deriv t x)).mul
        (by simpa using
            ((hηt_1.differentiable one_ne_zero x).hasDerivAt.const_mul t).const_add 1 :
          HasDerivAt (fun s ↦ 1 + t * deriv ηt s) (t * deriv (deriv ηt) x) x)).congr_deriv
        (by dsimp only [f'', Function.comp_apply]; ring)
    exact exists_w22_of_ftc ((continuous_valFun u).comp hφt_cont).continuousOn hf'_cont
      (fun x hx ↦ (hasDerivAt_valFun u (hφt_maps_Ioo t ht hx)).comp x (hφt_deriv t x))
      ((hf''_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      ⟨Mf, fun x hx ↦ hMf x (Ioo_subset_Icc_self hx)⟩
      fun _ hp _ hq ↦ integral_sub_of_ftc0'
        (hf''_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (fun _ hx ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
          (hf'_cont.mono (Icc_subset_Icc_right hx.2))
          (fun r hr ↦ hd_f' r ⟨hr.1, hr.2.trans_le hx.2⟩)
          ((hf''_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)).symm)
        hp hq
  let ut : ℝ → W22Unit := fun t ↦ if ht : |t| < δ then (hex_ut t ht).choose else u
  have hut_spec : ∀ t, |t| < δ →
      (∀ x ∈ Icc (0 : ℝ) 1, valFun (ut t) x = valFun u (φt t x)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, derivFun (ut t) x = derivFun u (φt t x) * (1 + t * deriv ηt x)) ∧
      ((deriv2Lp (ut t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦
        deriv2Cont u (φt t x) * (1 + t * deriv ηt x) ^ 2 +
          derivFun u (φt t x) * (t * deriv (deriv ηt) x)) := fun t ht ↦ by
    dsimp only [ut]; split_ifs; exact (hex_ut t ht).choose_spec
  have hut_0 : ut 0 = u := ext_valFun fun x hx ↦ by
    rw [(hut_spec 0 (by simpa using hδ)).1 x hx]; simp [φt]
  -- Prove `HasDerivAt ut ψ 0` in `W22Unit`.
  have hlin : ∀ c₀ c₁ : ℝ, HasDerivAt (fun t : ℝ ↦ c₀ + t * c₁) c₁ 0 := fun c₀ c₁ ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add c₀
  have hcomp_lin : ∀ {F : ℝ → ℝ} {F' x c : ℝ}, HasDerivAt F F' x →
      HasDerivAt (fun t ↦ F (x + t * c)) (F' * c) 0 := fun {F F' x c} hF ↦
    (hF.comp_of_eq (0 : ℝ) (hlin x c) (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hut_deriv : HasDerivAt ut ψ 0 := by
    have hslope : slope ut 0 = fun t ↦ t⁻¹ • (ut t - u) := by
      ext t; simp [slope_def_module, hut_0]
    rw [hasDerivAt_iff_tendsto_slope, hslope]
    have hnhds_δ : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < δ ∧ t ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ), self_mem_nhdsWithin]
        with t ht hne using ⟨by simpa [Metric.mem_ball, Real.dist_eq] using ht, hne⟩
    refine tendsto_W22Unit_of_components ?_ ?_ ?_
    · refine tendsto_L2_real_of_rep_bound (f := fun t x ↦ t⁻¹ * (valFun u (φt t x) - valFun u x))
        (g := g) (C := 2 * (max Mu1 0 * max M₀ 0)) ?_ ?_ ?_ ?_
      · filter_upwards [hnhds_δ] with t ⟨ht, _⟩
        have hval_eq : TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 (t⁻¹ • (ut t - u))) =
            TauCeti.Wkp.value 2 (t⁻¹ • (ut t - u)) := by
          rw [TauCeti.Wkp.value_succ, TauCeti.Wkp.value_one]
        rw [hval_eq]
        filter_upwards [value_ae_eq_valFun (t⁻¹ • (ut t - u)), ae_restrict_mem measurableSet_Ioo]
          with x hx hxI
        rw [hx, valFun_smul, valFun_sub, (hut_spec t ht).1 x (Ioo_subset_Icc_self hxI)]
      · have hval_eq : TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 ψ) = TauCeti.Wkp.value 2 ψ := by
          rw [TauCeti.Wkp.value_succ, TauCeti.Wkp.value_one]
        rw [hval_eq]
        filter_upwards [value_ae_eq_valFun ψ, ae_restrict_mem measurableSet_Ioo] with x hx hxI
        rw [hx, hψ_val x (Ioo_subset_Icc_self hxI)]
      · filter_upwards [hnhds_δ] with t ⟨ht, ht0⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxI
        have hxIcc := Ioo_subset_Icc_self hxI
        have h1 := abs_inv_mul_sub_le ht0 (le_max_right Mu1 0) (hM0_all x) (by
          simpa [Real.norm_eq_abs, φt] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := valFun u) (f' := derivFun u) (s := Icc (0 : ℝ) 1) (C := max Mu1 0)
            (fun _ hy ↦ hasDerivWithinAt_valFun_Icc' u le_rfl le_rfl hy)
            (fun _ hy ↦ (hMu1 _ hy).trans (le_max_left _ _))
            (convex_Icc 0 1) hxIcc (hφt_maps t ht hxIcc))
        have h2 : |g x| ≤ max Mu1 0 * max M₀ 0 := norm_mul_le_max (hMu1 x hxIcc) (hM₀ x hxIcc)
        linarith [abs_sub (t⁻¹ * (valFun u (φt t x) - valFun u x)) (g x)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxI
        have htend :=
          hasDerivAt_iff_tendsto_slope.1 (hcomp_lin (c := ηt x) (hasDerivAt_valFun u hxI))
        simpa [slope_def_field, φt, div_eq_inv_mul, g] using htend.sub_const (g x)
    · refine tendsto_L2_real_of_rep_bound
        (f := fun t x ↦ t⁻¹ * (derivFun u (φt t x) * (1 + t * deriv ηt x) - derivFun u x))
        (g := g') (C := 2 * (max Mu2 0 * max M₀ 0 + max Mu1 0 * max M₁ 0)) ?_ ?_ ?_ ?_
      · filter_upwards [hnhds_δ] with t ⟨ht, _⟩
        filter_upwards [show (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (t⁻¹ • (ut t - u))) :
          ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] derivFun (t⁻¹ • (ut t - u)) by
            simpa [TauCeti.Wkp.firstOrder_one] using gradient_ae_eq_derivFun (t⁻¹ • (ut t - u)),
          ae_restrict_mem measurableSet_Ioo] with x hx hxI
        rw [hx, derivFun_smul, derivFun_sub, (hut_spec t ht).2.1 x (Ioo_subset_Icc_self hxI)]
      · filter_upwards [show (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ψ) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)] derivFun ψ by
            simpa [TauCeti.Wkp.firstOrder_one] using gradient_ae_eq_derivFun ψ,
          ae_restrict_mem measurableSet_Ioo] with x hx hxI
        rw [hx, hψ_der x (Ioo_subset_Icc_self hxI)]
      · filter_upwards [hnhds_δ] with t ⟨ht, ht0⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxI
        have hxIcc := Ioo_subset_Icc_self hxI
        have hrew : t⁻¹ * (derivFun u (φt t x) * (1 + t * deriv ηt x) - derivFun u x) =
            t⁻¹ * (derivFun u (φt t x) - derivFun u x) + derivFun u (φt t x) * deriv ηt x := by
          field_simp [ht0]; ring
        have h1 := abs_inv_mul_sub_le ht0 (le_max_right Mu2 0) (hM0_all x) (by
          simpa [Real.norm_eq_abs, φt] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := derivFun u) (f' := deriv2Cont u) (s := Icc (0 : ℝ) 1) (C := max Mu2 0)
            (fun y hy ↦ hhd_du y hy)
            (fun _ hy ↦ (hMu2 _ hy).trans (le_max_left _ _))
            (convex_Icc 0 1) hxIcc (hφt_maps t ht hxIcc))
        have h2 : |derivFun u (φt t x) * deriv ηt x| ≤ max Mu1 0 * max M₁ 0 :=
          norm_mul_le_max (hMu1 _ (hφt_maps t ht hxIcc)) (hM₁ x hxIcc)
        have h3 : |g' x| ≤ max Mu2 0 * max M₀ 0 + max Mu1 0 * max M₁ 0 :=
          (abs_add_le _ _).trans (add_le_add (norm_mul_le_max (hMu2 x hxIcc) (hM₀ x hxIcc))
            (norm_mul_le_max (hMu1 x hxIcc) (hM₁ x hxIcc)))
        rw [hrew]
        have htri := (abs_sub _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
        linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxI
        have hd : HasDerivAt
            (fun t : ℝ ↦ derivFun u (x + t * ηt x) * (1 + t * deriv ηt x)) (g' x) 0 :=
          ((hcomp_lin (hdu_at x hxI)).fun_mul (hlin 1 (deriv ηt x))).congr_deriv
            (by dsimp only [g']; simp only [zero_mul, add_zero]; ring)
        simpa [slope_def_field, φt, div_eq_inv_mul] using
          (hasDerivAt_iff_tendsto_slope.1 hd).sub_const (g' x)
    · let C₂ : ℝ := (K₂ : ℝ) * max M₀ 0 + max Mu2 0 * (2 * max M₁ 0 + δ * max M₁ 0 ^ 2) +
        max Mu1 0 * max M₂ 0 + Mg
      refine tendsto_L2_real_of_rep_bound
        (f := fun t x ↦ t⁻¹ * (deriv2Cont u (φt t x) * (1 + t * deriv ηt x) ^ 2 +
          derivFun u (φt t x) * (t * deriv (deriv ηt) x) - deriv2Cont u x))
        (g := g'') (C := C₂) ?_ hψ_d2 ?_ ?_
      · filter_upwards [hnhds_δ] with t ⟨ht, _⟩
        rw [show deriv2Lp (t⁻¹ • (ut t - u)) = t⁻¹ • (deriv2Lp (ut t) - deriv2Lp u) by
          change deriv2L (t⁻¹ • (ut t - u)) = _; rw [map_smul, map_sub]; rfl]
        filter_upwards [Lp.coeFn_smul t⁻¹ (deriv2Lp (ut t) - deriv2Lp u),
          Lp.coeFn_sub (deriv2Lp (ut t)) (deriv2Lp u), (hut_spec t ht).2.2, hd2_ae]
          with x hsm hsb hut2 hu2
        rw [hsm]; change t⁻¹ * (deriv2Lp (ut t) - deriv2Lp u) x = _
        rw [hsb]; change t⁻¹ * (deriv2Lp (ut t) x - deriv2Lp u x) = _; rw [hut2, hu2]
      · filter_upwards [hnhds_δ] with t ⟨ht, ht0⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxI
        have hxIcc := Ioo_subset_Icc_self hxI
        have hrew : t⁻¹ * (deriv2Cont u (φt t x) * (1 + t * deriv ηt x) ^ 2 +
            derivFun u (φt t x) * (t * deriv (deriv ηt) x) - deriv2Cont u x) =
            t⁻¹ * (deriv2Cont u (φt t x) - deriv2Cont u x) +
              deriv2Cont u (φt t x) * (2 * deriv ηt x + t * deriv ηt x ^ 2) +
              derivFun u (φt t x) * deriv (deriv ηt) x := by field_simp [ht0]; ring
        have h1 := abs_inv_mul_sub_le ht0 K₂.coe_nonneg (hM0_all x) (by
          simpa [Real.dist_eq, φt] using hK₂.dist_le_mul (φt t x) (hφt_maps t ht hxIcc) x hxIcc)
        have h2 : |deriv2Cont u (φt t x) * (2 * deriv ηt x + t * deriv ηt x ^ 2)| ≤
            max Mu2 0 * (2 * max M₁ 0 + δ * max M₁ 0 ^ 2) := by
          rw [abs_mul]
          refine mul_le_mul ((hMu2 _ (hφt_maps t ht hxIcc)).trans (le_max_left _ _))
            ((abs_add_le _ _).trans (add_le_add (by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              exact mul_le_mul_of_nonneg_left (hM1_all x) (by norm_num)) (by
              rw [abs_mul, abs_pow]
              exact mul_le_mul ht.le (pow_le_pow_left₀ (abs_nonneg _) (hM1_all x) 2)
                (pow_nonneg (abs_nonneg _) 2) hδ.le))) (abs_nonneg _) (le_max_right _ _)
        have h3 : |derivFun u (φt t x) * deriv (deriv ηt) x| ≤ max Mu1 0 * max M₂ 0 :=
          norm_mul_le_max (hMu1 _ (hφt_maps t ht hxIcc)) (hM₂ x hxIcc)
        rw [hrew]; have h4 : |g'' x| ≤ Mg := hg''_bnd x hxIcc; dsimp only [C₂]
        have htri := (abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
        linarith
      · rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [volume.ae_ne a, volume.ae_ne (1 - a)] with x hnea hne1a hxI
        have hxU : x ∈ Ioo (0 : ℝ) a ∪ Ioo a (1 - a) ∪ Ioo (1 - a) 1 := by
          rcases lt_or_gt_of_ne hnea with h1 | h1
          · exact Or.inl (Or.inl ⟨hxI.1, h1⟩)
          · rcases lt_or_gt_of_ne hne1a with h2 | h2
            · exact Or.inl (Or.inr ⟨h1, h2⟩)
            · exact Or.inr ⟨h2, hxI.2⟩
        have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t * deriv ηt x) ^ 2) (2 * deriv ηt x) 0 :=
          ((hlin 1 (deriv ηt x)).fun_pow 2).congr_deriv (by ring)
        have h3 : HasDerivAt (fun t : ℝ ↦ derivFun u (x + t * ηt x) * (t * deriv (deriv ηt) x))
            (derivFun u x * deriv (deriv ηt) x) 0 :=
          ((hcomp_lin (c := ηt x) (hdu_at x hxI)).fun_mul (by
            simpa using (hasDerivAt_id (0 : ℝ)).mul_const (deriv (deriv ηt) x))).congr_deriv
            (by simp only [zero_mul, add_zero]; ring)
        have hd : HasDerivAt (fun t : ℝ ↦ deriv2Cont u (x + t * ηt x) * (1 + t * deriv ηt x) ^ 2 +
            derivFun u (x + t * ηt x) * (t * deriv (deriv ηt) x)) (g'' x) 0 :=
          (((hcomp_lin (hd2_d3 x hxU)).fun_mul h2).fun_add h3).congr_deriv
            (by dsimp only [g'']; simp only [zero_mul, add_zero]; ring)
        simpa [slope_def_field, φt, div_eq_inv_mul] using
          (hasDerivAt_iff_tendsto_slope.1 hd).sub_const (g'' x)
  -- Differentiate `ℬ(ut t)` and `posMeasure (ut t)` at `t = 0`.
  have hB_deriv : HasDerivAt (fun t ↦ bendingEnergy (ut t)) (-2 * C₁ * derivFun u a) 0 := by
    have hc := (hasFDerivAt_bendingEnergy u).comp_hasDerivAt_of_eq 0 hut_deriv hut_0.symm
    rw [bendingDerivL_apply, hDB_eq ψ
      (by rw [hψ_val 0 (left_mem_Icc.2 zero_le_one)]; simp [g, hηt_0])
      (by rw [hψ_val 1 (right_mem_Icc.2 zero_le_one)]; simp [g, hηt_1_val]),
      hψ_val a ⟨ha.1.le, by linarith [ha.2]⟩,
      hψ_val (1 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩] at hc
    refine hc.congr_deriv ?_
    dsimp only [g]
    rw [hηt_sym, hηt_near_a a (by rw [sub_self, abs_zero]; positivity),
      hsym.derivFun_one_sub ⟨ha.1.le, by linarith [ha.2]⟩]; ring
  have hpos_eq : ∀ᶠ t in 𝓝 (0 : ℝ), posMeasure (ut t) = 2 * a - t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht' : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    let at_ : ℝ := a - t / 2
    have hδ_ε : |t| < ε₀ / 2 := lt_of_lt_of_le ht' (min_le_left _ _)
    have hat_pos : 0 < at_ := by
      dsimp only [at_]; linarith [(abs_lt.1 hδ_ε).2, min_le_left (a / 2) ((1 - 2 * a) / 2), ha.1]
    have hat_half : at_ < 1 / 2 := by
      dsimp only [at_]; linarith [(abs_lt.1 hδ_ε).1, min_le_right (a / 2) ((1 - 2 * a) / 2), ha.2]
    have hφ_at : φt t at_ = a := by
      have hc : |at_ - a| ≤ ε₀ / 4 := by
        rw [show at_ - a = -(t / 2) by dsimp only [at_]; ring, abs_neg, abs_div,
          show |(2 : ℝ)| = 2 by norm_num]; linarith
      dsimp only [φt]; rw [hηt_near_a at_ hc]; dsimp only [at_]; ring
    have hφ_1at : φt t (1 - at_) = 1 - a := by rw [hφt_sym, hφ_at]
    have hset : {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun (ut t) x} = Ioo 0 at_ ∪ Ioo (1 - at_) 1 :=
      pos_set_eq_union_two_zeros ⟨hat_pos, hat_half⟩
        (by rw [(hut_spec t ht').1 at_ ⟨hat_pos.le, by linarith⟩, hφ_at]
            exact (show a ∈ {y ∈ Ioo (0 : ℝ) 1 | valFun u y = 0} by rw [hZ]; simp).2)
        (by rw [(hut_spec t ht').1 (1 - at_) ⟨by linarith, by linarith⟩, hφ_1at]
            exact (show 1 - a ∈ {y ∈ Ioo (0 : ℝ) 1 | valFun u y = 0} by rw [hZ]; simp).2)
        (fun x hx ↦ by
          rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · rw [(hut_spec t ht').1 x ⟨h0.le, by linarith⟩]
            exact hpos_outer _ (Or.inl ⟨by rw [← hφt_0 t]; exact hφt_mono t ht' h0,
              by rw [← hφ_at]; exact hφt_mono t ht' h1⟩)
          · rw [(hut_spec t ht').1 x ⟨by linarith, h1.le⟩]
            exact hpos_outer _ (Or.inr ⟨by rw [← hφ_1at]; exact hφt_mono t ht' h0,
              by rw [← hφt_1 t]; exact hφt_mono t ht' h1⟩))
        (fun x hx ↦ by
          rw [(hut_spec t ht').1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
          exact hneg_mid _ ⟨by rw [← hφ_at]; exact hφt_mono t ht' hx.1,
            by rw [← hφ_1at]; exact hφt_mono t ht' hx.2⟩)
    rw [posMeasure_def, hset, measureReal_union
      (Set.disjoint_left.2 fun _ hy1 hy2 ↦ by linarith [hy1.2, hy2.1]) measurableSet_Ioo
      (by simp) (by simp)]
    simp only [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hat_pos.le,
      show 1 - (1 - at_) = at_ by ring]
    dsimp only [at_]; ring
  have hE_deriv : HasDerivAt (fun t ↦ altCaffarelliEnergy θ (ut t))
      (-2 * C₁ * derivFun u a + θ * (-1)) 0 :=
    (hB_deriv.fun_add ((((hasDerivAt_id (0 : ℝ)).const_sub (2 * a)).congr_of_eventuallyEq
      hpos_eq).const_mul θ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ altCaffarelliEnergy_def θ (ut t))
  have hloc : IsLocalMin (fun t ↦ altCaffarelliEnergy θ (ut t)) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht' : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hs := (hut_spec t ht').1
    rw [hut_0]
    exact (isMinimizer_iff.1 hmin).2 (ut t) ⟨fun x hx ↦ by
      rw [hs (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, hs x hx, hφt_sym,
        hsym _ (hφt_maps t ht' hx)],
      by rw [hs 0 (left_mem_Icc.2 zero_le_one), hφt_0, hmin.1.2.1],
      by rw [hs 1 (right_mem_Icc.2 zero_le_one), hφt_1, hmin.1.2.2]⟩
  linarith [hloc.hasDerivAt_eq_zero hE_deriv]

/-- **Lemma 3.6 (, `AltCaffarelliElastica.tex`,
lines 653–689).**
For every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`), any finite measure `μ` supported on
`{u = 0}` satisfying `Dℬ(u)(φ) = -∫_{{u=0}} φ dμ` for all `φ ∈ W^{2,2}(0, 1)` vanishing at `0` and
`1`, and any `η ∈ C_0^∞(0, 1)`,
`∫_{{u=0}} u' η dμ = -θ ∫_{{u>0}} η' dx`. -/
theorem integral_derivFun_mul_radonMeasure_eq {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) {μ : Measure ℝ}
    (hfin : IsFiniteMeasure μ)
    (hsupp : μ ({x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}ᶜ) = 0)
    (heq : ∀ φ : W22Unit, valFun φ 0 = 0 → valFun φ 1 = 0 →
      bendingDeriv u φ = - ∫ x in {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}, valFun φ x ∂μ)
    {η : ℝ → ℝ} (hη_smooth : ContDiff ℝ ∞ η)
    (hη_supp : tsupport η ⊆ Ioo (0 : ℝ) 1) :
    ∫ x in {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}, derivFun u x * η x ∂μ =
      - θ * ∫ x in {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x}, deriv η x := by
  have hη_0 : η 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hη_supp hm).1.ne rfl
  have hη_1 : η 1 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hη_supp hm).2.ne rfl
  have hdη_cont : Continuous (deriv η) := hη_smooth.continuous_deriv (by simp)
  have hftc_η : ∀ {p q}, p ≤ q → ∫ x in Ioo p q, deriv η x = η q - η p := fun hpq ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpq]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hη_smooth.differentiable (by simp) x).hasDerivAt)
      (hdη_cont.intervalIntegrable _ _)
  rcases zero_set_dichotomy hθ hh hmin with hZ | ⟨a, ha, hZ, hpos_outer, hneg_mid⟩
  · have hu := eq_constW22_of_zero_set_empty hθ hh hmin hZ
    rw [hZ, setIntegral_empty, show {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} = Ioo 0 1 by
      ext; simp [hu, hh], hftc_η zero_le_one, hη_0, hη_1]; ring
  · obtain ⟨C₁, hC1_nn, _, _, _, _, _, _, hDB_eq⟩ :=
      exists_const_elastica_piecewise hθ hh hmin ha hZ
    have hcond : 2 * C₁ * derivFun u a = -θ :=
      inner_variation_free_boundary_cond hθ hh hmin ha hZ hpos_outer hneg_mid hDB_eq
    obtain ⟨hμ₀_fin, _, hμ₀_supp, hμ₀_int⟩ := dirac_pair_spec (a := a) (c := 2 * C₁) (by linarith)
    have hμ_eq := radonMeasure_unique hθ hh hmin hfin hμ₀_fin hsupp (hZ ▸ hμ₀_supp) heq
      fun φ h0 h1 ↦ by rw [hDB_eq φ h0 h1, hZ, hμ₀_int]; ring
    have hlhs : ∫ x in {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}, derivFun u x * η x ∂μ =
        2 * C₁ * derivFun u a * (η a - η (1 - a)) := by
      rw [hμ_eq, hZ, hμ₀_int, hmin.1.1.derivFun_one_sub ⟨ha.1.le, by linarith [ha.2]⟩]; ring
    have hpos_set : {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} = Ioo 0 a ∪ Ioo (1 - a) 1 :=
      pos_set_eq_union_two_zeros ha
        (show a ∈ {y ∈ Ioo (0 : ℝ) 1 | valFun u y = 0} by rw [hZ]; simp).2
        (show 1 - a ∈ {y ∈ Ioo (0 : ℝ) 1 | valFun u y = 0} by rw [hZ]; simp).2 hpos_outer hneg_mid
    have hrhs : ∫ x in {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x}, deriv η x = η a - η (1 - a) := by
      rw [hpos_set, setIntegral_union
        (Set.disjoint_left.2 fun _ hy1 hy2 ↦ by linarith [hy1.2, hy2.1, ha.2])
        measurableSet_Ioo (hdη_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hdη_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
        hftc_η ha.1.le, hftc_η (by linarith [ha.1]), hη_0, hη_1]; ring
    rw [hlhs, hrhs, hcond]

end Papers.arxiv_2610_34447
