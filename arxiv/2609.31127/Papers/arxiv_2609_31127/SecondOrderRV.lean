module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. van Parys,
   Bert Zwart, "Large and Moderate Deviations for Conservative Tail-Index Estimation",
   arXiv:2609.31127v1, https://arxiv.org/abs/2609.31127v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31127.SecondOrderAux

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Second-Order Regular Variation, de Haan–Ferreira Theorem 2.3.9, and Potter Rate Bounds

Completes the second-order regular variation machinery for conservative tail-index estimation from
Martijn Gösgens, Bart P. G. van Parys, and Bert Zwart, *Large and Moderate Deviations for
Conservative Tail-Index Estimation* (`arXiv:2609.31127`), re-exporting
`Papers.arxiv_2609_31127.SecondOrderAux`:

1. Direct `ρ = 0` case and full proof of de Haan–Ferreira Theorem 2.3.9
   (`exists_secondOrderAux_haan`) producing a Borel measurable `A₀ ~ A` with the uniform
   `eq:haan-soc` bound for both `ρ < 0` and `ρ = 0`.
2. Monotone majorant `astar A₀ t = sSup ((fun t' ↦ |A₀ t'|) '' Set.Ici t)` with asymptotics for
   `ρ < 0` and local stability (`eq:astar-local`) for `ρ = 0`.
3. Second-order Potter rate bound `potterRate_isBigO_of_soc` (`lem:potter-soc`).

## Main declarations

* `exists_secondOrderAux_haan`.
* `astar`, `astar_antitone_eventually`, `astar_rho_neg_isEquivalent`, `astar_rho_zero_local`,
  `astar_rho_zero_le_mul_sup_abs`.
* `potterRate_isBigO_of_soc`.

## Source correspondence

Corresponds to `body.tex` (`\label{lem:potter-soc}`,
`\label{eq:haan-soc}`, `\label{eq:astar-local}`, and line 892).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2609_31127

/-! ### 2 (continued). Direct `ρ = 0` Case and de Haan–Ferreira Theorem 2.3.9 -/

private lemma potter_ratio_le_of_le {g : ℝ → ℝ} {C T δ x y : ℝ}
    (hpot : ∀ x ≥ T, ∀ y ≥ T,
      g y / g x ≤ C * (y / x) ^ (0 : ℝ) * max ((y / x) ^ δ) ((y / x) ^ (-δ)))
    (hδ : 0 < δ) (hT : 0 < T) (hy : T ≤ y) (hx : T ≤ x) (hyx : y ≤ x) :
    g y / g x ≤ C * (x / y) ^ δ := by
  have hp := hpot x hx y hy
  rwa [Real.rpow_zero, mul_one, Asymptotics.max_rpow_eq_of_le_one (div_pos (hT.trans_le hy)
    (hT.trans_le hx)) ((div_le_one (hT.trans_le hx)).mpr hyx) hδ, ← inv_div x y,
    Real.inv_rpow (div_pos (hT.trans_le hx) (hT.trans_le hy)).le,
    ← Real.rpow_neg (div_pos (hT.trans_le hx) (hT.trans_le hy)).le, neg_neg] at hp

private lemma potter_inv_le_of_le {g : ℝ → ℝ} {C T T₀ δ t : ℝ}
    (hpot : ∀ x ≥ T, ∀ y ≥ T,
      g y / g x ≤ C * (y / x) ^ (0 : ℝ) * max ((y / x) ^ δ) ((y / x) ^ (-δ)))
    (hpos : ∀ x ≥ T, 0 < g x) (hC : 0 < C) (hδ : 0 < δ) (hT : 0 < T)
    (hT₀_T : T ≤ T₀) (hT₀_1 : 1 ≤ T₀) (ht : T₀ ≤ t) :
    (g t)⁻¹ ≤ (C / g T₀) * t ^ δ := by
  have ht_pos : 0 < t := (zero_lt_one.trans_le hT₀_1).trans_le ht
  have hgt_pos : 0 < g t := hpos t (hT₀_T.trans ht)
  have hgT₀_pos : 0 < g T₀ := hpos T₀ hT₀_T
  have hp := (div_le_iff₀ hgt_pos).mp (potter_ratio_le_of_le hpot hδ hT hT₀_T (hT₀_T.trans ht) ht)
  have ht_div : (t / T₀) ^ δ ≤ t ^ δ :=
    Real.rpow_le_rpow (div_nonneg ht_pos.le (by positivity)) (div_le_self ht_pos.le hT₀_1) hδ.le
  calc (g t)⁻¹ = g T₀ * (g T₀)⁻¹ * (g t)⁻¹ := by rw [mul_inv_cancel₀ hgT₀_pos.ne', one_mul]
    _ ≤ (C * t ^ δ * g t) * (g T₀)⁻¹ * (g t)⁻¹ := by
        gcongr; exact hp.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht_div hC.le) hgt_pos.le)
    _ = (C / g T₀) * t ^ δ := by field_simp [hgT₀_pos.ne', hgt_pos.ne']

private lemma measurable_intervalIntegrable_of_bdd {f : ℝ → ℝ} {c d : ℝ} (hm : Measurable f)
    (hb : ∃ C, ∀ x ∈ Ioc c d, |f x| ≤ C) (hcd : c ≤ d) :
    IntervalIntegrable f volume c d :=
  let ⟨C, hC⟩ := hb
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr
    (Measure.integrableOn_of_bounded (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
        simpa [Real.norm_eq_abs] using hC x hx))

private lemma intervalIntegral_ite_lt_left {f : ℝ → ℝ} {a s b M : ℝ}
    (hf : Measurable f) (hb : ∀ x ∈ Ioc a b, |f x| ≤ M) (has : a ≤ s) (hsb : s ≤ b) :
    ∫ x in a..b, (if x < s then f x else 0) = ∫ x in a..s, f x := by
  have hM : ∀ x ∈ Ioc a b, |if x < s then f x else 0| ≤ max M 0 := fun x hx ↦ by
    split_ifs <;> [exact (hb x hx).trans (le_max_left _ _); simp]
  have hm : Measurable fun x ↦ if x < s then f x else 0 :=
    Measurable.ite (measurableSet_Iio (a := s)) hf measurable_const
  have hzero : ∫ x in s..b, (if x < s then f x else 0) = 0 :=
    (intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hmem ↦ by
      rw [uIoc_of_le hsb] at hmem
      exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hmem.1.le h).elim)).trans
      intervalIntegral.integral_zero
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (measurable_intervalIntegrable_of_bdd hm ⟨max M 0, fun x hx ↦ hM x ⟨hx.1, hx.2.trans hsb⟩⟩
      has)
    (measurable_intervalIntegrable_of_bdd hm ⟨max M 0, fun x hx ↦ hM x ⟨has.trans_lt hx.1, hx.2⟩⟩
      hsb), hzero, add_zero]
  exact intervalIntegral.integral_congr_ae ((ae_iff.mpr (by simp) : ∀ᵐ x ∂volume, x ≠ s).mono
    fun x hx hmem ↦ by
      rw [uIoc_of_le has] at hmem
      exact ite_eq_left_iff.mpr fun h ↦ (h (lt_of_le_of_ne hmem.2 hx)).elim)

private lemma intervalIntegral_ite_lt_right {f : ℝ → ℝ} {a s b M : ℝ}
    (hf : Measurable f) (hb : ∀ x ∈ Ioc a b, |f x| ≤ M) (has : a ≤ s) (hsb : s ≤ b) :
    ∫ x in a..b, (if s < x then f x else 0) = ∫ x in s..b, f x := by
  have hM : ∀ x ∈ Ioc a b, |if s < x then f x else 0| ≤ max M 0 := fun x hx ↦ by
    split_ifs <;> [exact (hb x hx).trans (le_max_left _ _); simp]
  have hm : Measurable fun x ↦ if s < x then f x else 0 :=
    Measurable.ite (measurableSet_Ioi (a := s)) hf measurable_const
  have hzero : ∫ x in a..s, (if s < x then f x else 0) = 0 :=
    (intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hmem ↦ by
      rw [uIoc_of_le has] at hmem
      exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hmem.2 h).elim)).trans
      intervalIntegral.integral_zero
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (measurable_intervalIntegrable_of_bdd hm ⟨max M 0, fun x hx ↦ hM x ⟨hx.1, hx.2.trans hsb⟩⟩
      has)
    (measurable_intervalIntegrable_of_bdd hm ⟨max M 0, fun x hx ↦ hM x ⟨has.trans_lt hx.1, hx.2⟩⟩
      hsb), hzero, zero_add]
  exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hmem ↦ by
    rw [uIoc_of_le hsb] at hmem
    exact ite_eq_left_iff.mpr fun h ↦ (h hmem.1).elim)

private lemma socSlowlyVaryingPart_bdd {U : ℝ → ℝ} {α : ℝ}
    (hU_pos : ∀ t > (1 : ℝ), 0 < U t) (hU_mono : MonotoneOn U (Set.Ioi 1)) (hα : 0 < α)
    {b t : ℝ} (htb : t ≤ b) :
    0 ≤ socSlowlyVaryingPart U α t ∧ socSlowlyVaryingPart U α t ≤ U (max 2 b) := by
  have hmax1 : 1 < max 2 b := one_lt_two.trans_le (le_max_left 2 b)
  by_cases ht1 : 1 < t
  · refine ⟨(socSlowlyVaryingPart_pos hU_pos ht1).le, ?_⟩
    rw [socSlowlyVaryingPart_def, tailRestrict_def, ite_eq_left_iff.mpr fun hn ↦ (hn ht1).elim]
    exact (mul_le_of_le_one_left (hU_pos t ht1).le (Real.rpow_le_one_of_one_le_of_nonpos ht1.le
      (neg_nonpos.mpr (one_div_pos.mpr hα).le))).trans
      (hU_mono ht1 hmax1 (htb.trans (le_max_right 2 b)))
  · rw [socSlowlyVaryingPart_eq_zero_of_le (not_lt.mp ht1)]; exact ⟨le_rfl, (hU_pos _ hmax1).le⟩

private lemma socSlowlyVaryingPart_intervalIntegrable {U : ℝ → ℝ} {α : ℝ}
    (hU_pos : ∀ t > (1 : ℝ), 0 < U t) (hU_mono : MonotoneOn U (Set.Ioi 1)) (hα : 0 < α)
    (a b : ℝ) : IntervalIntegrable (socSlowlyVaryingPart U α) volume a b := by
  have hle : ∀ c d : ℝ, c ≤ d → IntervalIntegrable (socSlowlyVaryingPart U α) volume c d :=
    fun c d hcd ↦ measurable_intervalIntegrable_of_bdd (socSlowlyVaryingPart_measurable hU_mono α)
      ⟨U (max 2 d), fun x hx ↦ let hb := socSlowlyVaryingPart_bdd hU_pos hU_mono hα hx.2
        (abs_of_nonneg hb.1).symm ▸ hb.2⟩ hcd
  rcases le_total a b with hab | hba
  · exact hle a b hab
  · exact (hle b a hba).symm

private lemma socSlowlyVaryingPart_avg_sub {U : ℝ → ℝ} {α : ℝ}
    (hU_pos : ∀ t > (1 : ℝ), 0 < U t) (hU_mono : MonotoneOn U (Set.Ioi 1)) (hα : 0 < α)
    {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    let L := socSlowlyVaryingPart U α
    let M : ℝ → ℝ := fun t ↦ t⁻¹ * ∫ v in (2 : ℝ)..t, L v
    M b - M a = ∫ s in a..b, (L s - M s) / s := by
  intro L M
  have hL_meas := socSlowlyVaryingPart_measurable hU_mono α
  have hL_int := socSlowlyVaryingPart_intervalIntegrable hU_pos hU_mono hα
  have hM_prim : Continuous (fun t ↦ ∫ v in (2 : ℝ)..t, L v) :=
    intervalIntegral.continuous_primitive hL_int 2
  have hsub_le : ∀ {c d : ℝ}, 2 ≤ c → c ≤ d → M d - M c = ∫ s in c..d, (L s - M s) / s :=
    fun {c d} hc hcd ↦ by
      have hc0 : 0 < c := by linarith
      have h_not0 : ∀ {x₀ x₁ : ℝ}, c ≤ x₀ → x₀ ≤ x₁ → (0 : ℝ) ∉ uIcc x₀ x₁ :=
        fun hx₀ hx₀₁ h0 ↦ by rw [uIcc_of_le hx₀₁] at h0; linarith [hc, hx₀, h0.1]
      have h_pow2 : ∀ {x₀ x₁ : ℝ}, c ≤ x₀ → x₀ ≤ x₁ → ∫ s in x₀..x₁, s ^ (-2 : ℝ) = x₀⁻¹ - x₁⁻¹ :=
        fun hx₀ hx₀₁ ↦ by
          rw [_root_.integral_rpow (Or.inr ⟨by norm_num, h_not0 hx₀ hx₀₁⟩),
            show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]; ring
      let F : ℝ → ℝ → ℝ := fun s v ↦ if v < s then s ^ (-2 : ℝ) * L v else 0
      have hF_meas : Measurable (Function.uncurry F) :=
        Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
          ((measurable_fst.pow_const (-2 : ℝ)).mul (hL_meas.comp measurable_snd)) measurable_const
      have hF_bdd : ∀ s v : ℝ, s ∈ Ioc c d → v ≤ d →
          |s ^ (-2 : ℝ) * L v| ≤ c ^ (-2 : ℝ) * U (max 2 d) := fun s v hs hvd ↦ by
        have hLv := socSlowlyVaryingPart_bdd hU_pos hU_mono hα hvd
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hc0.trans hs.1).le _), abs_of_nonneg hLv.1]
        exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hc0 hs.1.le (by norm_num)) hLv.2 hLv.1
          (Real.rpow_nonneg hc0.le _)
      have hFb_nn : 0 ≤ c ^ (-2 : ℝ) * U (max 2 d) := mul_nonneg (Real.rpow_nonneg hc0.le _)
        ((socSlowlyVaryingPart_bdd hU_pos hU_mono hα (le_refl d)).1.trans
          (socSlowlyVaryingPart_bdd hU_pos hU_mono hα (le_refl d)).2)
      have hF_int : IntegrableOn (Function.uncurry F) (uIoc c d ×ˢ uIoc c d) volume := by
        rw [uIoc_of_le hcd]
        refine Measure.integrableOn_of_bounded (M := c ^ (-2 : ℝ) * U (max 2 d))
          (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
              exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          hF_meas.aestronglyMeasurable
          ((ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun p hp ↦ by
            simp only [Real.norm_eq_abs, Function.uncurry, F]
            split_ifs
            · exact hF_bdd p.1 p.2 hp.1 hp.2.2
            · rwa [abs_zero])
      have h_swap := MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int
      have h_lhs : ∫ s in c..d, ∫ v in c..d, F s v =
          ∫ s in c..d, s ^ (-2 : ℝ) * ∫ v in c..s, L v := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le hcd] at hs; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral_ite_lt_left (measurable_const.mul hL_meas)
          (fun v hv ↦ hF_bdd s v hs hv.2) hs.1.le hs.2
      have h_rhs : ∫ v in c..d, ∫ s in c..d, F s v = ∫ v in c..d, L v * (v⁻¹ - d⁻¹) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hv ↦ ?_)
        rw [uIoc_of_le hcd] at hv; dsimp only [F]
        rw [intervalIntegral_ite_lt_right (f := fun s ↦ s ^ (-2 : ℝ) * L v)
            ((measurable_id.pow_const (-2 : ℝ)).mul measurable_const)
            (fun s hs ↦ hF_bdd s v hs hv.2) hv.1.le hv.2, intervalIntegral.integral_mul_const,
          h_pow2 hv.1.le hv.2, mul_comm]
      have h_inv_ne : ∀ x ∈ uIcc c d, x ≠ 0 := fun x hx h0 ↦ h_not0 le_rfl hcd (h0 ▸ hx)
      have hLv_int : IntervalIntegrable (fun v ↦ L v / v) volume c d := by
        simpa only [div_eq_mul_inv] using
          (hL_int c d).mul_continuousOn (continuousOn_inv₀.mono h_inv_ne)
      have hM_int : IntervalIntegrable (fun s ↦ M s / s) volume c d :=
        ContinuousOn.intervalIntegrable (ContinuousOn.div
          ((continuousOn_inv₀.mono h_inv_ne).mul hM_prim.continuousOn) continuousOn_id h_inv_ne)
      have h_inner_int :
          IntervalIntegrable (fun s ↦ s ^ (-2 : ℝ) * ∫ v in c..s, L v) volume c d :=
        ContinuousOn.intervalIntegrable (ContinuousOn.mul
          ((continuousOn_id.rpow_const fun s hs ↦ Or.inl (h_inv_ne s hs)).congr fun _ _ ↦ rfl)
          (intervalIntegral.continuous_primitive hL_int c).continuousOn)
      have h_Ms_eq : ∫ s in c..d, M s / s =
          (c⁻¹ - d⁻¹) * (∫ v in (2 : ℝ)..c, L v) +
            ((∫ v in c..d, L v / v) - d⁻¹ * ∫ v in c..d, L v) := by
        have hcon : ∫ s in c..d, M s / s = ∫ s in c..d,
            (s ^ (-2 : ℝ) * (∫ v in (2 : ℝ)..c, L v) + s ^ (-2 : ℝ) * ∫ v in c..s, L v) := by
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
          rw [uIoc_of_le hcd] at hs; have hs_pos : 0 < s := hc0.trans hs.1; dsimp only [M]
          rw [← intervalIntegral.integral_add_adjacent_intervals (hL_int 2 c) (hL_int c s),
            mul_add, ← mul_add, show s ^ (-2 : ℝ) = s⁻¹ * s⁻¹ by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le,
                Real.rpow_natCast]; field_simp [hs_pos.ne']]
          ring
        rw [hcon, intervalIntegral.integral_add
            ((intervalIntegral.intervalIntegrable_rpow (Or.inr (h_not0 le_rfl hcd))).mul_const _)
            h_inner_int,
          intervalIntegral.integral_mul_const, h_pow2 le_rfl hcd, ← h_lhs, h_swap, h_rhs]
        congr 1
        rw [show ∫ v in c..d, L v * (v⁻¹ - d⁻¹) = ∫ v in c..d, (L v / v - d⁻¹ * L v) from
            intervalIntegral.integral_congr_ae (Eventually.of_forall fun v _ ↦ by ring),
          intervalIntegral.integral_sub hLv_int ((hL_int c d).const_mul d⁻¹),
          intervalIntegral.integral_const_mul]
      have h_D_eq :
          ∫ s in c..d, (L s - M s) / s = (∫ s in c..d, L s / s) - ∫ s in c..d, M s / s := by
        simpa only [sub_div] using intervalIntegral.integral_sub hLv_int hM_int
      have h_split_d : ∫ v in (2 : ℝ)..d, L v = (∫ v in (2 : ℝ)..c, L v) + ∫ v in c..d, L v :=
        (intervalIntegral.integral_add_adjacent_intervals (hL_int 2 c) (hL_int c d)).symm
      rw [h_D_eq, h_Ms_eq]; dsimp only [M]; rw [h_split_d]; ring
  rcases le_total a b with hab | hba
  · exact hsub_le ha hab
  · rw [intervalIntegral.integral_symm, ← hsub_le hb hba]; ring

private lemma integral_rv_zero_bound {g : ℝ → ℝ} {t t₁ ε δ x : ℝ}
    (ht_pos : 0 < t) (htt₁ : t₁ ≤ t) (htx_t₁ : t₁ ≤ t * x) (hx : 0 < x) (hδ : 0 < δ)
    (hε : 0 < ε) (hg_int : IntervalIntegrable (fun u ↦ (g (t * u) / g t - 1) / u) volume 1 x)
    (hbound : ∀ u > (0 : ℝ), t₁ ≤ t * u →
      |g (t * u) / g t - 1| ≤ min (ε / 2) (ε * δ / 4) * u ^ (0 : ℝ) *
        max (u ^ (δ / 2)) (u ^ (-(δ / 2)))) :
    |∫ u in (1 : ℝ)..x, (g (t * u) / g t - 1) / u| ≤ (ε / 2) * max (x ^ δ) (x ^ (-δ)) := by
  let ε' : ℝ := min (ε / 2) (ε * δ / 4)
  rcases le_total 1 x with hx1 | hx1
  · have h_mono : ∫ u in (1 : ℝ)..x, |(g (t * u) / g t - 1) / u| ≤
        ∫ u in (1 : ℝ)..x, ε' * u ^ (δ / 2 - 1) := by
      refine intervalIntegral.integral_mono_on hx1 hg_int.abs
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul ε') fun u hu ↦ ?_
      have hu_pos : 0 < u := one_pos.trans_le hu.1
      have hbu := hbound u hu_pos (htt₁.trans (le_mul_of_one_le_right ht_pos.le hu.1))
      rw [Real.rpow_zero, mul_one, Asymptotics.max_rpow_eq_of_one_le hu.1 (half_pos hδ)] at hbu
      rw [abs_div, abs_of_pos hu_pos, show δ / 2 - 1 = δ / 2 + (-1) by ring,
        Real.rpow_add hu_pos, Real.rpow_neg_one, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right hbu (inv_nonneg.mpr hu_pos.le)).trans_eq (mul_assoc _ _ _)
    have h_pow : ∫ u in (1 : ℝ)..x, ε' * u ^ (δ / 2 - 1) = ε' * ((x ^ (δ / 2) - 1) / (δ / 2)) := by
      rw [intervalIntegral.integral_const_mul, _root_.integral_rpow (Or.inl (by linarith)),
        Real.one_rpow]; ring_nf
    calc |∫ u in (1 : ℝ)..x, (g (t * u) / g t - 1) / u|
        ≤ ∫ u in (1 : ℝ)..x, |(g (t * u) / g t - 1) / u| :=
          intervalIntegral.abs_integral_le_integral_abs hx1
      _ ≤ ε' * ((x ^ (δ / 2) - 1) / (δ / 2)) := h_mono.trans_eq h_pow
      _ ≤ (ε * δ / 4) * (x ^ (δ / 2) / (δ / 2)) := mul_le_mul (min_le_right _ _)
          (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (half_pos hδ).le)
          (div_nonneg (sub_nonneg.mpr (Real.one_le_rpow hx1 (half_pos hδ).le)) (half_pos hδ).le)
          (by positivity)
      _ = (ε / 2) * x ^ (δ / 2) := by field_simp [hδ.ne']; ring
      _ ≤ (ε / 2) * max (x ^ δ) (x ^ (-δ)) := mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans (le_max_left _ _))
          (by linarith)
  · rw [intervalIntegral.integral_symm x 1, abs_neg]
    have h_mono : ∫ u in x..1, |(g (t * u) / g t - 1) / u| ≤
        ∫ u in x..1, ε' * u ^ (-δ / 2 - 1) := by
      refine intervalIntegral.integral_mono_on hx1 hg_int.symm.abs
        ((intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 ↦ by
          rw [uIcc_of_le hx1] at h0; linarith [hx, h0.1])).const_mul ε') fun u hu ↦ ?_
      have hu_pos : 0 < u := hx.trans_le hu.1
      have hbu := hbound u hu_pos (htx_t₁.trans (mul_le_mul_of_nonneg_left hu.1 ht_pos.le))
      rw [Real.rpow_zero, mul_one,
        Asymptotics.max_rpow_eq_of_le_one hu_pos hu.2 (half_pos hδ)] at hbu
      rw [abs_div, abs_of_pos hu_pos, show -δ / 2 - 1 = -(δ / 2) + (-1) by ring,
        Real.rpow_add hu_pos, Real.rpow_neg_one, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right hbu (inv_nonneg.mpr hu_pos.le)).trans_eq (mul_assoc _ _ _)
    have h_pow : ∫ u in x..1, ε' * u ^ (-δ / 2 - 1) =
        ε' * ((x ^ (-(δ / 2)) - 1) / (δ / 2)) := by
      rw [intervalIntegral.integral_const_mul, _root_.integral_rpow (Or.inr ⟨by linarith,
        fun h0 ↦ by rw [uIcc_of_le hx1] at h0; linarith [hx, h0.1]⟩), Real.one_rpow,
        show -δ / 2 - 1 + 1 = -(δ / 2) by ring]
      field_simp [hδ.ne']; ring
    have h1_le : 1 ≤ x ^ (-(δ / 2)) := by
      rw [Real.rpow_neg hx.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hx _)).mpr
        (Real.rpow_le_one hx.le hx1 (half_pos hδ).le)
    calc |∫ u in x..1, (g (t * u) / g t - 1) / u|
        ≤ ∫ u in x..1, |(g (t * u) / g t - 1) / u| :=
          intervalIntegral.abs_integral_le_integral_abs hx1
      _ ≤ ε' * ((x ^ (-(δ / 2)) - 1) / (δ / 2)) := h_mono.trans_eq h_pow
      _ ≤ (ε * δ / 4) * (x ^ (-(δ / 2)) / (δ / 2)) := mul_le_mul (min_le_right _ _)
          (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (half_pos hδ).le)
          (div_nonneg (sub_nonneg.mpr h1_le) (half_pos hδ).le) (by positivity)
      _ = (ε / 2) * x ^ (-(δ / 2)) := by field_simp [hδ.ne']; ring
      _ ≤ (ε / 2) * max (x ^ δ) (x ^ (-δ)) := mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)).trans (le_max_right _ _))
          (by linarith)

private lemma exists_secondOrderAux_haan_zero {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A 0) :
    ∃ A₀ : ℝ → ℝ, Measurable A₀ ∧ A₀ ~[atTop] A ∧ IsSignedRegularlyVarying A₀ 0 ∧
      Tendsto A₀ atTop (𝓝 0) ∧
      ((∀ᶠ t in atTop, 0 < A₀ t) ∨ (∀ᶠ t in atTop, A₀ t < 0)) ∧
      Asymptotics.IsRegularlyVarying (fun t ↦ |A₀ t|) 0 ∧
      ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ t₀ > (1 : ℝ), ∀ t ≥ t₀, ∀ x > (0 : ℝ), t * x ≥ t₀ →
        |((U (t * x) / U t - x ^ (1 / α)) / A₀ t) - x ^ (1 / α) * secondOrderKernel 0 x| ≤
          ε * x ^ (1 / α + 0) * max (x ^ δ) (x ^ (-δ)) := by
  obtain ⟨hα, _, hU_pos, hU_mono, hA_srv, _, _⟩ := satisfiesSecondOrderCond_def U α A 0 ▸ hsoc
  let L := socSlowlyVaryingPart U α; let Baux := socRatioAux U α 0
  have hL_sv := socSlowlyVaryingPart_isSlowlyVarying hsoc
  have hL_meas := socSlowlyVaryingPart_measurable hU_mono α
  have hBA := socRatioAux_isEquivalent hsoc
  have hB_srv : IsSignedRegularlyVarying Baux 0 := hA_srv.of_isEquivalent hBA
  have hB_rv : Asymptotics.IsRegularlyVarying (fun t ↦ |Baux t|) 0 :=
    abs_socRatioAux_isRegularlyVarying hsoc
  have hB_abs_meas : Measurable (fun t ↦ |Baux t|) :=
    continuous_abs.measurable.comp (socRatioAux_measurable hU_mono α 0)
  have hL_bdd : ∀ {b t : ℝ}, t ≤ b → 0 ≤ L t ∧ L t ≤ U (max 2 b) := fun htb ↦
    socSlowlyVaryingPart_bdd hU_pos hU_mono hα htb
  have hL_int := socSlowlyVaryingPart_intervalIntegrable hU_pos hU_mono hα
  let M : ℝ → ℝ := fun t ↦ t⁻¹ * ∫ v in (2 : ℝ)..t, L v
  let D : ℝ → ℝ := fun t ↦ L t - M t
  let A₀ : ℝ → ℝ := fun t ↦ D t / L t
  have hM_meas : Measurable M :=
    measurable_inv.mul (intervalIntegral.continuous_primitive hL_int 2).measurable
  have hD_meas : Measurable D := hL_meas.sub hM_meas
  have hA₀_meas : Measurable A₀ := hD_meas.div hL_meas
  have hA₀B_lim : Tendsto (fun t ↦ A₀ t / Baux t) atTop (𝓝 1) := by
    obtain ⟨T_unif, hT_unif⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_soc_ratio_mul_aux hsoc (a := 1 / 2) (b := 2) (by norm_num)) 1 one_pos)
    obtain ⟨C_L, hCL_pos, T_L, hTL_pos, hL_pos_P, hpot_L⟩ :=
      hL_sv.hasPotterBound hL_meas (1 / 16 : ℝ) (by norm_num)
    obtain ⟨C_B, hCB_pos, T_B, hTB_pos, hB_pos_P, hpot_B⟩ :=
      hB_rv.hasPotterBound hB_abs_meas (1 / 16 : ℝ) (by norm_num)
    let T₀ : ℝ := max (max 2 T_unif) (max T_L T_B)
    have hT₀_2 : 2 ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
    have hT₀_unif : T_unif ≤ T₀ := (le_max_right _ _).trans (le_max_left _ _)
    have hT₀_L : T_L ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hT₀_B : T_B ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
    have hT₀_pos : 0 < T₀ := by linarith
    let K₁ : ℝ := Real.log 2 + 1
    have hK₁_pos : 0 < K₁ := by linarith [Real.log_pos one_lt_two]
    have h_unif_bound : ∀ s ≥ T₀, ∀ r ∈ Icc (1 / 2 : ℝ) 2,
        |(L (s * r) / L s - 1) / Baux s| ≤ K₁ := fun s hs r hr ↦ by
      have hd := hT_unif s (hT₀_unif.trans hs) r hr
      rw [Real.dist_eq, secondOrderKernel_zero, abs_sub_comm] at hd
      have hlog : |Real.log r| ≤ Real.log 2 := abs_le.mpr
        ⟨by rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith [hr.1]),
         Real.log_le_log (by linarith [hr.1]) hr.2⟩
      dsimp only [K₁]
      linarith [abs_sub_abs_le_abs_sub ((L (s * r) / L s - 1) / Baux s) (Real.log r),
        abs_le.mp hlog]
    let F_int : ℝ → ℝ → ℝ := fun t u ↦ if 2 / t < u then (1 - L (t * u) / L t) / Baux t else 0
    have h_rep : ∀ t ≥ T₀, D t / (L t * Baux t) =
        2 / (t * Baux t) + ∫ u in Ioc (0 : ℝ) 1, F_int t u := fun t ht ↦ by
      have ht2 : 2 ≤ t := hT₀_2.trans ht; have ht_pos : 0 < t := by linarith
      have hLt_pos : 0 < L t := hL_pos_P t (hT₀_L.trans ht)
      have hBt_ne : Baux t ≠ 0 := abs_pos.mp (hB_pos_P t (hT₀_B.trans ht))
      have hFb : ∀ u ∈ Ioc (0 : ℝ) 1,
          |(1 - L (t * u) / L t) / Baux t| ≤ (1 + U (max 2 t) / L t) / |Baux t| := fun u hu ↦ by
        have hLb := hL_bdd (mul_le_of_le_one_right ht_pos.le hu.2)
        rw [abs_div]; refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
        rw [abs_one, abs_div, abs_of_nonneg hLb.1, abs_of_pos hLt_pos]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right hLb.2 hLt_pos.le)
      have h_ite : ∫ u in Ioc (0 : ℝ) 1, F_int t u =
          ∫ u in (2 / t)..1, (1 - L (t * u) / L t) / Baux t := by
        rw [← intervalIntegral.integral_of_le zero_le_one]; dsimp only [F_int]
        exact intervalIntegral_ite_lt_right
          ((measurable_const.sub ((hL_meas.comp
            (measurable_const.mul measurable_id)).div_const _)).div_const _)
          hFb (by positivity) ((div_le_one ht_pos).mpr ht2)
      have h_ch : ∫ u in (2 / t)..1, (1 - L (t * u) / L t) / Baux t =
          ((t - 2) * L t - ∫ v in (2 : ℝ)..t, L v) / (t * L t * Baux t) := by
        rw [intervalIntegral.integral_comp_mul_left (fun v ↦ (1 - L v / L t) / Baux t) ht_pos.ne',
          smul_eq_mul, mul_div_cancel₀ 2 ht_pos.ne', mul_one,
          show (fun v ↦ (1 - L v / L t) / Baux t) = fun v ↦ (L t - L v) / (L t * Baux t) from
            funext fun v ↦ by dsimp only [L]; rw [one_sub_div hLt_pos.ne', div_div],
          intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
            (hL_int 2 t), intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [h_ite, h_ch]; dsimp only [D, M, L, Baux] at *
      field_simp [ht_pos.ne', hLt_pos.ne', hBt_ne]; ring
    have hUT₀_pos : 0 < U T₀ := hU_pos T₀ (one_lt_two.trans_le hT₀_2)
    have hLT₀_pos : 0 < L T₀ := hL_pos_P T₀ hT₀_L
    have hBT₀_pos : 0 < |Baux T₀| := hB_pos_P T₀ hT₀_B
    have h_tail_zero : Tendsto (fun t ↦ 2 / (t * Baux t)) atTop (𝓝 0) := by
      have hp0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15 / 16)).const_mul
        (2 * C_B / |Baux T₀|)
      rw [mul_zero] at hp0
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hp0)
      filter_upwards [eventually_ge_atTop T₀] with t ht
      have ht_pos : 0 < t := hT₀_pos.trans_le ht
      have hB_inv := potter_inv_le_of_le hpot_B hB_pos_P hCB_pos (by norm_num) hTB_pos hT₀_B
        (by linarith) ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul,
        abs_of_pos ht_pos, show -(15 / 16 : ℝ) = -1 + 1 / 16 by norm_num, Real.rpow_add ht_pos,
        Real.rpow_neg_one]
      calc 2 / (t * |Baux t|) = 2 * t⁻¹ * |Baux t|⁻¹ := by ring
        _ ≤ 2 * t⁻¹ * ((C_B / |Baux T₀|) * t ^ (1 / 16 : ℝ)) := by gcongr
        _ = (2 * C_B / |Baux T₀|) * (t⁻¹ * t ^ (1 / 16 : ℝ)) := by ring
    let C_geom : ℝ := K₁ * C_L * C_B / (1 - (2 : ℝ) ^ (-1 / 8 : ℝ)) + K₁
    let C_tail : ℝ := (1 + U T₀ * (C_L / L T₀)) * (C_B / |Baux T₀|) * T₀ ^ (1 / 8 : ℝ)
    let C_dom : ℝ := max C_geom C_tail
    have h1_sub_pos : 0 < 1 - (2 : ℝ) ^ (-1 / 8 : ℝ) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
    have h_dom_bound : ∀ t ≥ T₀, ∀ u ∈ Ioc (0 : ℝ) 1, |F_int t u| ≤ C_dom * u ^ (-1 / 4 : ℝ) :=
      fun t ht u hu ↦ by
        have ht_pos : 0 < t := hT₀_pos.trans_le ht
        have hu_pow_le : u ^ (-1 / 8 : ℝ) ≤ u ^ (-1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2 (by norm_num)
        have h1_le_u : 1 ≤ u ^ (-1 / 4 : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2 (by norm_num : (-1 / 4 : ℝ) ≤ 0)
        by_cases htu_lt : 2 / t < u
        · dsimp only [F_int]; rw [ite_eq_left_iff.mpr fun h ↦ (h htu_lt).elim]
          have hLt_pos : 0 < L t := hL_pos_P t (hT₀_L.trans ht)
          have hBt_pos : 0 < |Baux t| := hB_pos_P t (hT₀_B.trans ht)
          have hBt_ne : Baux t ≠ 0 := abs_pos.mp hBt_pos
          by_cases hu_small : t * u < T₀
          · have hL_inv := potter_inv_le_of_le hpot_L hL_pos_P hCL_pos (by norm_num) hTL_pos hT₀_L
              (by linarith) ht
            have hB_inv := potter_inv_le_of_le hpot_B hB_pos_P hCB_pos (by norm_num) hTB_pos hT₀_B
              (by linarith) ht
            have hLtu_pos : 0 < L (t * u) := socSlowlyVaryingPart_pos hU_pos
              (one_lt_two.trans ((div_lt_iff₀' ht_pos).mp htu_lt))
            have hLtu_le : L (t * u) ≤ U T₀ := by
              have h1 := (hL_bdd hu_small.le).2; rwa [max_eq_right hT₀_2] at h1
            have ht_18 : t ^ (1 / 8 : ℝ) ≤ T₀ ^ (1 / 8 : ℝ) * u ^ (-1 / 8 : ℝ) :=
              (Real.rpow_le_rpow ht_pos.le ((lt_div_iff₀ hu.1).mpr hu_small).le
                (by norm_num)).trans_eq (by
                  rw [div_eq_mul_inv, Real.mul_rpow hT₀_pos.le (inv_nonneg.mpr hu.1.le),
                    Real.inv_rpow hu.1.le, ← Real.rpow_neg hu.1.le, neg_div])
            have h_num : |1 - L (t * u) / L t| ≤ (1 + U T₀ * (C_L / L T₀)) * t ^ (1 / 16 : ℝ) := by
              refine (abs_sub _ _).trans ?_
              rw [abs_one, abs_div, abs_of_pos hLtu_pos, abs_of_pos hLt_pos, div_eq_mul_inv]
              calc 1 + L (t * u) * (L t)⁻¹
                  ≤ t ^ (1 / 16 : ℝ) + U T₀ * ((C_L / L T₀) * t ^ (1 / 16 : ℝ)) :=
                    add_le_add (Real.one_le_rpow (by linarith) (by norm_num))
                      (mul_le_mul hLtu_le hL_inv (inv_nonneg.mpr hLt_pos.le) hUT₀_pos.le)
                _ = (1 + U T₀ * (C_L / L T₀)) * t ^ (1 / 16 : ℝ) := by ring
            rw [abs_div, div_eq_mul_inv]
            calc |1 - L (t * u) / L t| * |Baux t|⁻¹
                ≤ ((1 + U T₀ * (C_L / L T₀)) * t ^ (1 / 16 : ℝ)) *
                    ((C_B / |Baux T₀|) * t ^ (1 / 16 : ℝ)) :=
                  mul_le_mul h_num hB_inv (inv_nonneg.mpr hBt_pos.le) (by positivity)
              _ = (1 + U T₀ * (C_L / L T₀)) * (C_B / |Baux T₀|) * t ^ (1 / 8 : ℝ) := by
                  rw [show t ^ (1 / 8 : ℝ) = t ^ (1 / 16 : ℝ) * t ^ (1 / 16 : ℝ) by
                    rw [← Real.rpow_add ht_pos]; norm_num]; ring
              _ ≤ C_tail * u ^ (-1 / 8 : ℝ) :=
                  (mul_le_mul_of_nonneg_left ht_18 (by positivity)).trans_eq
                    (by dsimp only [C_tail]; ring)
              _ ≤ C_dom * u ^ (-1 / 4 : ℝ) := mul_le_mul (le_max_right _ _) hu_pow_le
                  (Real.rpow_nonneg hu.1.le _) (by positivity)
          · push Not at hu_small
            let m : ℕ := ⌊-Real.log u / Real.log 2⌋₊; let r : ℝ := u * (2 : ℝ) ^ m
            have hm_nn : 0 ≤ -Real.log u / Real.log 2 :=
              div_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2))
                (Real.log_pos one_lt_two).le
            have hr_le : r ≤ 1 := by
              have hm_le : Real.log ((2 : ℝ) ^ m) ≤ Real.log u⁻¹ := by
                rw [Real.log_pow, Real.log_inv]
                exact (le_div_iff₀ (Real.log_pos one_lt_two)).mp (Nat.floor_le hm_nn)
              have hpow := (Real.log_le_log_iff (pow_pos two_pos m) (inv_pos.mpr hu.1)).mp hm_le
              exact (mul_le_mul_of_nonneg_left hpow hu.1.le).trans_eq (mul_inv_cancel₀ hu.1.ne')
            have hr_gt : 1 / 2 < r := by
              have hm_lt := (div_lt_iff₀ (Real.log_pos one_lt_two)).mp
                (Nat.lt_floor_add_one (-Real.log u / Real.log 2))
              rw [add_mul, one_mul, ← Real.log_pow, ← Real.log_mul (pow_pos two_pos m).ne'
                two_pos.ne', ← Real.log_inv] at hm_lt
              have hu_inv := (Real.log_lt_log_iff (inv_pos.mpr hu.1) (by positivity)).mp hm_lt
              rw [inv_lt_iff_one_lt_mul₀' hu.1] at hu_inv; dsimp only [r]; linarith
            let s : ℕ → ℝ := fun j ↦ t * u * (2 : ℝ) ^ j
            have hs_ge : ∀ j : ℕ, T₀ ≤ s j := fun j ↦
              hu_small.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
            have hs_le : ∀ j ≤ m, s j ≤ t := fun j hj ↦ by
              have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hj
              have hu0 := hu.1.le
              calc s j = t * (u * (2 : ℝ) ^ j) := by dsimp only [s]; ring
                _ ≤ t * (u * (2 : ℝ) ^ m) := by gcongr
                _ ≤ t := (mul_le_mul_of_nonneg_left hr_le ht_pos.le).trans_eq (mul_one t)
            have h_id : (1 - L (t * u) / L t) / Baux t =
                (∑ j ∈ Finset.range m, ((L (2 * s j) / L (s j) - 1) / Baux (s j)) *
                  (L (s j) / L t) * (Baux (s j) / Baux t)) - ((L (t * r) / L t - 1) / Baux t) := by
              have h_term : ∀ j ∈ Finset.range m,
                  ((L (2 * s j) / L (s j) - 1) / Baux (s j)) * (L (s j) / L t) *
                    (Baux (s j) / Baux t) =
                  L (s (j + 1)) / (L t * Baux t) - L (s j) / (L t * Baux t) := fun j _ ↦ by
                have hLs := hL_pos_P (s j) (hT₀_L.trans (hs_ge j))
                have hBs : Baux (s j) ≠ 0 := abs_pos.mp (hB_pos_P (s j) (hT₀_B.trans (hs_ge j)))
                rw [show s (j + 1) = 2 * s j by dsimp only [s]; rw [pow_succ']; ring]
                exact soc_dyad_term_eq hLs.ne' hBs hLt_pos.ne' hBt_ne
              rw [Finset.sum_congr rfl h_term,
                Finset.sum_range_sub (fun j ↦ L (s j) / (L t * Baux t)),
                show s 0 = t * u by dsimp only [s]; simp,
                show s m = t * r by dsimp only [s, r]; ring]
              dsimp only [L, Baux] at *; field_simp [hLt_pos.ne', hBt_ne]; ring
            have h_term_le : ∀ j ∈ Finset.range m,
                |((L (2 * s j) / L (s j) - 1) / Baux (s j)) * (L (s j) / L t) *
                  (Baux (s j) / Baux t)| ≤
                (K₁ * C_L * C_B) * u ^ (-1 / 8 : ℝ) * ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ j :=
              fun j hj ↦ by
                have hsj_ge := hs_ge j; have hsj_le := hs_le j (Finset.mem_range.mp hj).le
                have hsj_pos : 0 < s j := hT₀_pos.trans_le hsj_ge
                have h1 := h_unif_bound (s j) hsj_ge 2 ⟨by norm_num, le_rfl⟩
                have h2 := potter_ratio_le_of_le hpot_L (by norm_num) hTL_pos
                  (hT₀_L.trans hsj_ge) (hT₀_L.trans ht) hsj_le
                have h3 := potter_ratio_le_of_le hpot_B (by norm_num) hTB_pos
                  (hT₀_B.trans hsj_ge) (hT₀_B.trans ht) hsj_le
                have h_ts : (t / s j) ^ (1 / 8 : ℝ) =
                    u ^ (-1 / 8 : ℝ) * ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ j := by
                  rw [show t / s j = u⁻¹ * ((2 : ℝ) ^ j)⁻¹ by
                      dsimp only [s]; field_simp [ht_pos.ne', hu.1.ne'],
                    Real.mul_rpow (inv_nonneg.mpr hu.1.le)
                      (inv_nonneg.mpr (pow_nonneg two_pos.le j)),
                    Real.inv_rpow hu.1.le, ← Real.rpow_neg hu.1.le,
                    Real.inv_rpow (pow_nonneg two_pos.le j),
                    ← Real.rpow_neg (pow_nonneg two_pos.le j), two_pow_rpow_swap, neg_div]
                rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (hL_pos_P _ (hT₀_L.trans hsj_ge)).le
                  hLt_pos.le), abs_div (Baux (s j)), mul_comm 2 (s j)]
                calc |(L (s j * 2) / L (s j) - 1) / Baux (s j)| * (L (s j) / L t) *
                      (|Baux (s j)| / |Baux t|)
                    ≤ K₁ * (C_L * (t / s j) ^ (1 / 16 : ℝ)) * (C_B * (t / s j) ^ (1 / 16 : ℝ)) :=
                      mul_le_mul (mul_le_mul h1 h2
                        (div_nonneg (hL_pos_P _ (hT₀_L.trans hsj_ge)).le hLt_pos.le) hK₁_pos.le)
                        h3 (div_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
                  _ = K₁ * C_L * C_B * (t / s j) ^ (1 / 8 : ℝ) := by
                      rw [show (t / s j) ^ (1 / 8 : ℝ) = (t / s j) ^ (1 / 16 : ℝ) *
                        (t / s j) ^ (1 / 16 : ℝ) by
                          rw [← Real.rpow_add (div_pos ht_pos hsj_pos)]; norm_num]; ring
                  _ = (K₁ * C_L * C_B) * u ^ (-1 / 8 : ℝ) * ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ j := by
                      rw [h_ts]; ring
            have h_geom : ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ j ≤
                (1 - (2 : ℝ) ^ (-1 / 8 : ℝ))⁻¹ := by
              rw [← one_div]; refine (le_div_iff₀ h1_sub_pos).mpr ?_
              rw [geom_sum_mul_neg]
              linarith [pow_nonneg (Real.rpow_nonneg two_pos.le (-1 / 8 : ℝ)) m]
            have h_sum_le : |∑ j ∈ Finset.range m, ((L (2 * s j) / L (s j) - 1) / Baux (s j)) *
                (L (s j) / L t) * (Baux (s j) / Baux t)| ≤
                (K₁ * C_L * C_B / (1 - (2 : ℝ) ^ (-1 / 8 : ℝ))) * u ^ (-1 / 8 : ℝ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h_term_le).trans ?_)
              rw [← Finset.mul_sum]
              exact (mul_le_mul_of_nonneg_left h_geom
                (mul_nonneg (by positivity) (Real.rpow_nonneg hu.1.le _))).trans_eq (by ring)
            rw [h_id]
            calc |_ - _|
                ≤ |∑ j ∈ Finset.range m, _| + |(L (t * r) / L t - 1) / Baux t| := abs_sub _ _
              _ ≤ (K₁ * C_L * C_B / (1 - (2 : ℝ) ^ (-1 / 8 : ℝ))) * u ^ (-1 / 8 : ℝ) + K₁ :=
                  add_le_add h_sum_le (h_unif_bound t ht r ⟨hr_gt.le, hr_le.trans one_le_two⟩)
              _ ≤ (K₁ * C_L * C_B / (1 - (2 : ℝ) ^ (-1 / 8 : ℝ))) * u ^ (-1 / 4 : ℝ) +
                    K₁ * u ^ (-1 / 4 : ℝ) :=
                  add_le_add
                    (mul_le_mul_of_nonneg_left hu_pow_le (div_nonneg (by positivity) h1_sub_pos.le))
                    (le_mul_of_one_le_right hK₁_pos.le h1_le_u)
              _ = C_geom * u ^ (-1 / 4 : ℝ) := by dsimp only [C_geom]; ring
              _ ≤ C_dom * u ^ (-1 / 4 : ℝ) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.1.le _)
        · dsimp only [F_int]; rw [ite_eq_right_iff.mpr fun h ↦ (htu_lt h).elim, abs_zero]
          exact mul_nonneg (le_trans (add_nonneg (div_nonneg (by positivity) h1_sub_pos.le)
            hK₁_pos.le) (le_max_left _ _)) (Real.rpow_nonneg hu.1.le _)
    have h_int_lim : Tendsto (fun t ↦ ∫ u in Ioc (0 : ℝ) 1, F_int t u) atTop
        (𝓝 (∫ u in Ioc (0 : ℝ) 1, -Real.log u)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ C_dom * u ^ (-1 / 4 : ℝ))
        (Eventually.of_forall fun t ↦ (Measurable.ite measurableSet_Ioi
          (((measurable_const.sub ((hL_meas.comp (measurable_const.mul measurable_id)).div_const
            _)).div_const _)) measurable_const).aestronglyMeasurable) ?_ ?_ ?_
      · filter_upwards [eventually_ge_atTop T₀] with t ht
        exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ by
          simpa [Real.norm_eq_abs] using h_dom_bound t ht u hu
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 4)).const_mul
            C_dom)
      · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
        have h_lim_u : Tendsto (fun t ↦ (1 - L (t * u) / L t) / Baux t) atTop
            (𝓝 (-Real.log u)) := by
          have h2 := (socSlowlyVaryingPart_tendsto_div_sub_aux hsoc hu.1).neg
          rw [secondOrderKernel_zero] at h2
          exact h2.congr fun t ↦ by dsimp only [L, Baux]; ring
        refine h_lim_u.congr' ((eventually_gt_atTop (2 / u)).mono fun t ht ↦ ?_)
        dsimp only [F_int]
        exact (ite_eq_left_iff.mpr fun h ↦
          (h ((div_lt_iff₀ ((div_pos two_pos hu.1).trans ht)).mpr
            ((div_lt_iff₀' hu.1).mp ht))).elim).symm
    have h_int_val : ∫ u in Ioc (0 : ℝ) 1, -Real.log u = 1 := by
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_neg,
        _root_.integral_log_from_zero, Real.log_one]; norm_num
    rw [h_int_val] at h_int_lim
    refine (h_tail_zero.add h_int_lim).congr' ?_ |>.trans (by rw [zero_add])
    filter_upwards [eventually_ge_atTop T₀] with t ht
    have hLt_pos : 0 < L t := hL_pos_P t (hT₀_L.trans ht)
    have hBt_ne : Baux t ≠ 0 := abs_pos.mp (hB_pos_P t (hT₀_B.trans ht))
    rw [← h_rep t ht]; dsimp only [A₀]; field_simp [hLt_pos.ne', hBt_ne]
  obtain ⟨hA₀A, hA₀_srv, hA₀_zero, hA₀_sign, hA₀_rv⟩ :=
    socAux_properties_of_tendsto_div hsoc hA₀B_lim
  have hL_ev : ∀ᶠ t in atTop, 0 < L t :=
    (eventually_gt_atTop (1 : ℝ)).mono fun _ ht ↦ socSlowlyVaryingPart_pos hU_pos ht
  obtain ⟨hD_srv, hD_sign⟩ := signedRV_sign_of_mul_slowlyVarying (D := D) hL_ev hL_sv
    hA₀_srv hA₀_sign (hL_ev.mono fun t hLt ↦ by dsimp only [A₀]; rw [mul_div_cancel₀ _ hLt.ne'])
  refine ⟨A₀, hA₀_meas, hA₀A, hA₀_srv, hA₀_zero, hA₀_sign, hA₀_rv, fun ε hε δ hδ ↦ ?_⟩
  let ε' : ℝ := min (ε / 2) (ε * δ / 4)
  have hε' : 0 < ε' := lt_min (half_pos hε) (by positivity)
  obtain ⟨t₁, ht₁, hbound⟩ := rv_ratio_sub_rpow_bound le_rfl hD_meas
    hD_srv.abs_isRegularlyVarying hD_sign ε' hε' (δ / 2) (half_pos hδ)
  obtain ⟨T_nz, hT_nz⟩ :=
    eventually_atTop.mp (hA₀_srv.eventually_ne_zero.and hD_srv.eventually_ne_zero)
  refine ⟨max (max t₁ 2) T_nz, one_lt_two.trans_le ((le_max_right _ _).trans (le_max_left _ _)),
    fun t ht x hx htx ↦ ?_⟩
  have ht2 : 2 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htx2 : 2 ≤ t * x := (le_max_right _ _).trans ((le_max_left _ _).trans htx)
  have ht1 : 1 < t := one_lt_two.trans_le ht2
  have htt₁ : t₁ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have htxt₁ : t₁ ≤ t * x := (le_max_left _ _).trans ((le_max_left _ _).trans htx)
  have hLt_pos : 0 < L t := socSlowlyVaryingPart_pos hU_pos ht1
  have hDt_ne : D t ≠ 0 := (hT_nz t ((le_max_right _ _).trans ht)).2
  have hD_bdd : ∀ b : ℝ, 2 ≤ b → ∃ C_D, 0 ≤ C_D ∧ ∀ s ∈ Icc 2 b, |D s| ≤ C_D := fun b hb ↦ by
    refine ⟨U (max 2 b) + 2⁻¹ * b * U (max 2 b), by
      have hU_mb : 0 < U (max 2 b) := hU_pos _ (one_lt_two.trans_le (le_max_left 2 b)); nlinarith,
      fun s hs ↦ ?_⟩
    have hLs := hL_bdd hs.2
    have h_int_nn : 0 ≤ ∫ v in (2 : ℝ)..s, L v :=
      intervalIntegral.integral_nonneg hs.1 fun v hv ↦ (hL_bdd (hv.2.trans hs.2)).1
    have h_int_le : ∫ v in (2 : ℝ)..s, L v ≤ b * U (max 2 b) :=
      ((intervalIntegral.integral_mono_on hs.1 (hL_int 2 s) intervalIntegrable_const
        fun v hv ↦ (hL_bdd (hv.2.trans hs.2)).2).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right (by linarith [hs.2]) (hLs.1.trans hLs.2))
    have hMs : 0 ≤ M s ∧ M s ≤ 2⁻¹ * b * U (max 2 b) :=
      ⟨mul_nonneg (inv_nonneg.mpr (by linarith [hs.1])) h_int_nn,
        (mul_le_mul (inv_anti₀ two_pos hs.1) h_int_le h_int_nn (by norm_num)).trans_eq (by ring)⟩
    exact (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg hLs.1]; exact hLs.2) (by rw [abs_of_nonneg hMs.1]; exact hMs.2))
  have hg_ii : ∀ a b : ℝ, 0 < a → a ≤ b → 2 ≤ t * a →
      IntervalIntegrable (fun u ↦ (D (t * u) / D t - 1) / u) volume a b :=
    fun a b ha hab hta ↦ by
      obtain ⟨C_D, hCD_nn, hCD⟩ := hD_bdd (t * b)
        (hta.trans (mul_le_mul_of_nonneg_left hab (by linarith)))
      refine measurable_intervalIntegrable_of_bdd (((hD_meas.comp
        (measurable_const.mul measurable_id)).div_const _).sub measurable_const |>.div
        measurable_id) ⟨(C_D / |D t| + 1) * a⁻¹, fun u hu ↦ ?_⟩ hab
      rw [abs_div, abs_of_pos (ha.trans hu.1), div_eq_mul_inv]
      refine mul_le_mul ((abs_sub _ _).trans ?_) (inv_anti₀ ha hu.1.le)
        (inv_nonneg.mpr (ha.trans hu.1).le)
        (add_nonneg (div_nonneg hCD_nn (abs_nonneg _)) zero_le_one)
      rw [abs_one, abs_div]
      exact add_le_add (div_le_div_of_nonneg_right (hCD _
        ⟨hta.trans (mul_le_mul_of_nonneg_left hu.1.le (by linarith)),
          mul_le_mul_of_nonneg_left hu.2 (by linarith)⟩) (abs_nonneg _)) le_rfl
  have hg_int : IntervalIntegrable (fun u ↦ (D (t * u) / D t - 1) / u) volume 1 x := by
    rcases le_total 1 x with hx1 | hx1
    · exact hg_ii 1 x one_pos hx1 (by simpa using ht2)
    · exact (hg_ii x 1 hx hx1 htx2).symm
  have hinv_int : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 1 x :=
    ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun u hu ↦ by
      rcases le_total 1 x with hx1 | hx1 <;>
        [rw [uIcc_of_le hx1] at hu; rw [uIcc_of_ge hx1] at hu] <;>
        exact ne_of_gt (by linarith [hx, hu.1]))
  have h_diff_int : ∫ u in (1 : ℝ)..x, (D (t * u) / D t - 1) / u =
      (M (t * x) - M t) / D t - Real.log x := by
    have h_main_int : IntervalIntegrable (fun u ↦ (D (t * u) / D t) / u) volume 1 x := by
      convert hg_int.add hinv_int using 1; ext u; ring
    have heq : ∫ u in (1 : ℝ)..x, (D (t * u) / D t - 1) / u =
        (∫ u in (1 : ℝ)..x, (D (t * u) / D t) / u) - ∫ u in (1 : ℝ)..x, u⁻¹ := by
      rw [show (fun u ↦ (D (t * u) / D t - 1) / u) = fun u ↦ (D (t * u) / D t) / u - u⁻¹ from
        funext fun u ↦ by ring]
      exact intervalIntegral.integral_sub h_main_int hinv_int
    have h_ch : ∫ u in (1 : ℝ)..x, (D (t * u) / D t) / u = (M (t * x) - M t) / D t := by
      rw [show (fun u ↦ (D (t * u) / D t) / u) = fun u ↦ t * (D (t * u) / (D t * (t * u))) from
          funext fun u ↦ by field_simp [(by linarith : t ≠ 0)],
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
        (fun s ↦ D s / (D t * s)) (by linarith : t ≠ 0), smul_eq_mul, mul_one,
        ← mul_assoc, mul_inv_cancel₀ (by linarith : t ≠ 0), one_mul,
        show (fun s ↦ D s / (D t * s)) = fun s ↦ (D s / s) / D t from funext fun s ↦ by ring,
        intervalIntegral.integral_div, socSlowlyVaryingPart_avg_sub hU_pos hU_mono hα ht2 htx2]
    rw [heq, h_ch, _root_.integral_inv_of_pos one_pos hx, div_one]
  have h_id : (U (t * x) / U t - x ^ (1 / α)) / A₀ t - x ^ (1 / α) * secondOrderKernel 0 x =
      x ^ (1 / α) * ((D (t * x) / D t - 1) + ∫ u in (1 : ℝ)..x, (D (t * u) / D t - 1) / u) := by
    rw [socSlowlyVaryingPart_eq_div_sub ht1 hx (one_lt_two.trans_le htx2),
      secondOrderKernel_zero, h_diff_int]
    have hDt_eq : D t = L t * A₀ t := by dsimp only [A₀]; rw [mul_div_cancel₀ _ hLt_pos.ne']
    have hL_diff : L (t * x) - L t = (D (t * x) - D t) + (M (t * x) - M t) := by
      dsimp only [D]; ring
    have h_term_eq : (L (t * x) / L t - 1) / A₀ t = (L (t * x) - L t) / D t := by
      rw [hDt_eq]; field_simp [hLt_pos.ne', hDt_ne]
    rw [mul_div_assoc, show (socSlowlyVaryingPart U α (t * x) / socSlowlyVaryingPart U α t - 1) /
      A₀ t = (L (t * x) - L t) / D t from h_term_eq, hL_diff]
    field_simp [hDt_ne]; ring
  have h1 := hbound t htt₁ x hx htxt₁
  have h2 := integral_rv_zero_bound (by linarith : 0 < t) htt₁ htxt₁ hx hδ hε hg_int
    (fun u hu_pos htu ↦ by simpa [Real.rpow_zero] using hbound t htt₁ u hu_pos htu)
  have h1_le : |D (t * x) / D t - 1| ≤ (ε / 2) * max (x ^ δ) (x ^ (-δ)) := by
    rw [Real.rpow_zero, mul_one] at h1
    rcases le_total 1 x with hx1 | hx1
    · rw [Asymptotics.max_rpow_eq_of_one_le hx1 (half_pos hδ)] at h1
      exact h1.trans (mul_le_mul (min_le_left _ _)
        ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans (le_max_left _ _))
        (Real.rpow_nonneg hx.le _) (half_pos hε).le)
    · rw [Asymptotics.max_rpow_eq_of_le_one hx hx1 (half_pos hδ)] at h1
      exact h1.trans (mul_le_mul (min_le_left _ _)
        ((Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)).trans (le_max_right _ _))
        (Real.rpow_nonneg hx.le _) (half_pos hε).le)
  have h_bound_x : |(D (t * x) / D t - 1) + ∫ u in (1 : ℝ)..x, (D (t * u) / D t - 1) / u| ≤
      ε * max (x ^ δ) (x ^ (-δ)) := (abs_add_le _ _).trans (by linarith)
  rw [h_id, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _), add_zero]
  exact (mul_le_mul_of_nonneg_left h_bound_x (Real.rpow_pos_of_pos hx _).le).trans_eq (by ring)

/-- Direct proof of de Haan–Ferreira Theorem 2.3.9 (`\label{eq:haan-soc}`),
producing a Borel measurable `A₀ ~ A` with eventual constant sign and regular variation of `|A₀|`,
together with the full uniform bound for both `ρ < 0` and `ρ = 0`. -/
theorem exists_secondOrderAux_haan {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ} {ρ : ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A ρ) :
    ∃ A₀ : ℝ → ℝ, Measurable A₀ ∧ A₀ ~[atTop] A ∧ IsSignedRegularlyVarying A₀ ρ ∧
      Tendsto A₀ atTop (𝓝 0) ∧
      ((∀ᶠ t in atTop, 0 < A₀ t) ∨ (∀ᶠ t in atTop, A₀ t < 0)) ∧
      Asymptotics.IsRegularlyVarying (fun t ↦ |A₀ t|) ρ ∧
      ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ t₀ > (1 : ℝ), ∀ t ≥ t₀, ∀ x > (0 : ℝ), t * x ≥ t₀ →
        |((U (t * x) / U t - x ^ (1 / α)) / A₀ t) - x ^ (1 / α) * secondOrderKernel ρ x| ≤
          ε * x ^ (1 / α + ρ) * max (x ^ δ) (x ^ (-δ)) := by
  rcases lt_or_eq_of_le (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).2.1 with hneg | rfl
  · exact exists_secondOrderAux_haan_neg hsoc hneg
  · exact exists_secondOrderAux_haan_zero hsoc

/-! ### 3. Monotone Majorant `astar` -/

/-- Monotone majorant $A^*(t) := \sup_{t' \ge t} |A_0(t')|$ (`body.tex:940`). -/
def astar (A₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun t' ↦ |A₀ t'|) '' Set.Ici t)

lemma astar_def (A₀ : ℝ → ℝ) (t : ℝ) :
    astar A₀ t = sSup ((fun t' ↦ |A₀ t'|) '' Set.Ici t) := (rfl)

lemma bddAbove_abs_image_Ici_eventually {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ t in atTop, BddAbove ((fun t' ↦ |f t'|) '' Set.Ici t) := by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hf 1 one_pos
  refine eventually_atTop.mpr ⟨T, fun t ht ↦ ⟨1, ?_⟩⟩
  rintro _ ⟨t', ht', rfl⟩; simpa [Real.dist_eq] using (hT t' (ht.trans ht')).le

lemma abs_le_astar_eventually {A₀ : ℝ → ℝ} (hA₀ : Tendsto A₀ atTop (𝓝 0)) :
    ∀ᶠ t in atTop, |A₀ t| ≤ astar A₀ t :=
  (bddAbove_abs_image_Ici_eventually hA₀).mono fun t hb ↦ le_csSup hb ⟨t, le_rfl, rfl⟩

lemma astar_tendsto_zero {A₀ : ℝ → ℝ} (hA₀ : Tendsto A₀ atTop (𝓝 0)) :
    Tendsto (astar A₀) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hA₀ (ε / 2) (half_pos hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hbd : ∀ y ∈ (fun t' ↦ |A₀ t'|) '' Set.Ici t, y ≤ ε / 2 := by
    rintro _ ⟨t', ht', rfl⟩; simpa [Real.dist_eq] using (hT t' (ht.trans ht')).le
  have h_le : astar A₀ t ≤ ε / 2 := csSup_le ⟨|A₀ t|, ⟨t, le_rfl, rfl⟩⟩ hbd
  have h_ge : 0 ≤ astar A₀ t := (abs_nonneg (A₀ t)).trans (le_csSup ⟨ε / 2, hbd⟩ ⟨t, le_rfl, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_ge]; linarith

theorem astar_antitone_eventually {A₀ : ℝ → ℝ} (hA₀ : Tendsto A₀ atTop (𝓝 0)) :
    ∃ T : ℝ, ∀ t₁ ≥ T, ∀ t₂ ≥ t₁, astar A₀ t₂ ≤ astar A₀ t₁ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (bddAbove_abs_image_Ici_eventually hA₀)
  exact ⟨T, fun t₁ ht₁ t₂ ht₂ ↦ csSup_le_csSup (hT t₁ ht₁) ⟨|A₀ t₂|, ⟨t₂, le_rfl, rfl⟩⟩
    (Set.image_mono (Set.Ici_subset_Ici.mpr ht₂))⟩

theorem astar_rho_neg_isEquivalent {A₀ A : ℝ → ℝ} {ρ : ℝ} (hA₀_meas : Measurable A₀)
    (hA₀_eq : A₀ ~[atTop] A) (hA₀_rv : Asymptotics.IsRegularlyVarying (fun t ↦ |A₀ t|) ρ)
    (hρ : ρ < 0) :
    astar A₀ ~[atTop] (fun t ↦ |A t|) :=
  (Asymptotics.isEquivalent_iff_tendsto_one
    (isEquivalent_ne_zero_left (isEquivalent_abs hA₀_eq).symm hA₀_rv.eventually_ne_zero)).mpr
    (abs_isEquivalent_tendsto_sup hA₀_meas hA₀_eq hA₀_rv hρ)

theorem astar_rho_zero_local {A₀ : ℝ → ℝ} (hA₀_meas : Measurable A₀)
    (hA₀_rv : Asymptotics.IsRegularlyVarying (fun t ↦ |A₀ t|) 0)
    (hA₀_zero : Tendsto A₀ atTop (𝓝 0)) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, astar A₀ (c * t) ≤ (1 + ε) * astar A₀ t := by
  intro ε hε
  obtain ⟨T_u, hTu⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (hA₀_rv.tendstoUniformlyOn_div (continuous_abs.measurable.comp hA₀_meas) (a := c) (b := 1) hc0)
    ε hε)
  obtain ⟨T_b, hTb⟩ := eventually_atTop.mp (bddAbove_abs_image_Ici_eventually hA₀_zero)
  obtain ⟨T_ne, hTne⟩ := eventually_atTop.mp hA₀_rv.eventually_ne_zero
  refine eventually_atTop.mpr ⟨max (max T_ne (T_b / c)) (max T_u 1), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t :=
    zero_lt_one.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  have ht_b : T_b ≤ t := ((div_le_iff₀' hc0).mp ((le_max_right _ _).trans
    ((le_max_left _ _).trans ht))).trans (mul_le_of_le_one_left ht_pos.le hc1.le)
  have ha_le : |A₀ t| ≤ astar A₀ t := le_csSup (hTb t ht_b) ⟨t, le_rfl, rfl⟩
  refine csSup_le ⟨|A₀ (c * t)|, ⟨c * t, le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨t', ht', rfl⟩
  rcases le_or_gt t t' with htt' | htt'
  · exact (le_csSup (hTb t ht_b) ⟨t', htt', rfl⟩).trans
      (le_mul_of_one_le_left ((abs_nonneg (A₀ t)).trans ha_le) (by linarith))
  · have hd := hTu t ((le_max_left _ _).trans ((le_max_right _ _).trans ht)) (t' / t)
      ⟨(le_div_iff₀ ht_pos).mpr ht', (div_le_one ht_pos).mpr htt'.le⟩
    rw [Real.dist_eq, Real.rpow_zero, div_mul_cancel₀ t' ht_pos.ne', abs_sub_lt_iff] at hd
    have h_pos_t : 0 < |A₀ t| := lt_of_le_of_ne (abs_nonneg _)
      (hTne t ((le_max_left _ _).trans ((le_max_left _ _).trans ht))).symm
    exact ((div_le_iff₀ h_pos_t).mp (by linarith [hd.1])).trans
      (mul_le_mul_of_nonneg_left ha_le (by linarith))

theorem astar_rho_zero_le_mul_sup_abs {A₀ A : ℝ → ℝ} (hA₀_eq : A₀ ~[atTop] A)
    (hA₀_zero : Tendsto A₀ atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in atTop,
      astar A₀ t ≤ (1 + ε) * sSup ((fun t' ↦ |A t'|) '' Set.Ici t) := by
  intro ε hε
  have hA_zero : Tendsto A atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hA₀_zero.norm.const_mul 2))
    filter_upwards [Asymptotics.isLittleO_iff.mp hA₀_eq (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    simp only [Pi.sub_apply, Real.norm_eq_abs] at ht ⊢
    linarith [abs_sub_abs_le_abs_sub (A t) (A₀ t), abs_sub_comm (A₀ t) (A t)]
  obtain ⟨T_m, hTm⟩ := eventually_atTop.mp ((Asymptotics.isLittleO_iff.mp hA₀_eq hε).and
    (bddAbove_abs_image_Ici_eventually hA_zero))
  refine eventually_atTop.mpr ⟨T_m, fun t ht ↦ csSup_le ⟨|A₀ t|, ⟨t, le_rfl, rfl⟩⟩ ?_⟩
  rintro _ ⟨t', ht', rfl⟩
  have h1 := (hTm t' (ht.trans ht')).1
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h1
  exact (by linarith [abs_sub_abs_le_abs_sub (A₀ t') (A t')] : |A₀ t'| ≤ (1 + ε) * |A t'|).trans
    (mul_le_mul_of_nonneg_left (le_csSup (hTm t ht).2 ⟨t', ht', rfl⟩) (by linarith))

/-! ### 4. Second-Order Potter Rate Bound (`lem:potter-soc`) -/

/-- Under the second-order condition with $\rho < 0$, the Potter rate satisfies
$\varepsilon(t) = \mathcal{O}(|A(t)|)$ (`\label{lem:potter-soc}`). -/
theorem potterRate_isBigO_of_soc {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ} {ρ : ℝ}
    (h : SatisfiesSecondOrderCond U α A ρ) (hρ : ρ < 0) :
    ∃ C > (0 : ℝ), ∃ T > (1 : ℝ), ∀ t ≥ T,
      ({ε : ℝ | 0 < ε ∧ ∀ y ≥ t, ∀ x ≥ y,
        (1 - ε) * (x / y) ^ ((1 - ε) / α) ≤ U x / U y ∧
          U x / U y ≤ (1 + ε) * (x / y) ^ ((1 + ε) / α)}).Nonempty ∧
      potterRate U α t ≤ C * |A t| := by
  have hα : 0 < α := (satisfiesSecondOrderCond_def U α A ρ ▸ h).1
  have hneg_ρ : 0 < -ρ := neg_pos.mpr hρ
  obtain ⟨A₀, hA₀_meas, hA₀_eq, hA₀_srv, hA₀_zero, _, hA₀_rv, h_haan⟩ :=
    exists_secondOrderAux_haan h
  obtain ⟨t₀, ht₀, hbound⟩ := h_haan (-ρ)⁻¹ (inv_pos.mpr hneg_ρ) (-ρ / 2) (half_pos hneg_ρ)
  obtain ⟨T_m, hTm⟩ := eventually_atTop.mp
    ((bddAbove_abs_image_Ici_eventually hA₀_zero).and
      (((astar_tendsto_zero hA₀_zero).eventually (Iio_mem_nhds (half_pos hneg_ρ))).and
        (hA₀_srv.eventually_ne_zero.and
          (Asymptotics.isLittleO_iff.mp
            (astar_rho_neg_isEquivalent hA₀_meas hA₀_eq hA₀_rv hρ) one_pos))))
  refine ⟨4 / (-ρ), div_pos (by norm_num) hneg_ρ, max t₀ T_m,
    ht₀.trans_le (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht_0 : t₀ ≤ t := (le_max_left _ _).trans ht
  obtain ⟨ht_b, ht_s, ht_ne, ht_A⟩ := hTm t ((le_max_right _ _).trans ht)
  let ε : ℝ := (2 / (-ρ)) * astar A₀ t
  have hε_pos : 0 < ε := mul_pos (div_pos two_pos hneg_ρ)
    ((abs_pos.mpr ht_ne).trans_le (le_csSup ht_b ⟨t, le_rfl, rfl⟩))
  have hε_lt1 : ε < 1 :=
    (mul_lt_mul_of_pos_left ht_s (div_pos two_pos hneg_ρ)).trans_eq (by field_simp [hρ.ne])
  have hε_mem : ε ∈ {ε : ℝ | 0 < ε ∧ ∀ y ≥ t, ∀ x ≥ y,
      (1 - ε) * (x / y) ^ ((1 - ε) / α) ≤ U x / U y ∧
        U x / U y ≤ (1 + ε) * (x / y) ^ ((1 + ε) / α)} := by
    refine ⟨hε_pos, fun y hy x hxy ↦ ?_⟩
    have hy_0 : t₀ ≤ y := ht_0.trans hy
    have hy_pos : 0 < y := zero_lt_one.trans_le (ht₀.le.trans hy_0)
    let z : ℝ := x / y
    have hz1 : 1 ≤ z := (one_le_div hy_pos).mpr hxy
    have hz_pos : 0 < z := zero_lt_one.trans_le hz1
    have hbz := hbound y hy_0 z hz_pos (by rw [mul_div_cancel₀ x hy_pos.ne']; exact hy_0.trans hxy)
    rw [mul_div_cancel₀ x hy_pos.ne'] at hbz
    let w : ℝ := z ^ (ρ / 2)
    have hw_pos : 0 < w := Real.rpow_pos_of_pos hz_pos _
    have hw_le1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1 (by linarith)
    have hw2 : 0 ≤ 1 - w ^ 2 := by nlinarith
    have hz_ρ : z ^ ρ = w ^ 2 := by
      dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; congr 1; ring
    have hw_prod : z ^ ρ * z ^ (-ρ / 2) = w := by
      dsimp only [w]; rw [← Real.rpow_add hz_pos]; congr 1; ring
    have h_abs : |U x / U y - z ^ (1 / α)| ≤ ε * z ^ (1 / α) := by
      have hAy_ne : A₀ y ≠ 0 := (hTm y (((le_max_right _ _).trans ht).trans hy)).2.2.1
      have hA_le : |A₀ y| ≤ astar A₀ t := le_csSup ht_b ⟨y, hy, rfl⟩
      have h_mul' : |(U x / U y - z ^ (1 / α)) - A₀ y * z ^ (1 / α) * secondOrderKernel ρ z| ≤
          (-ρ)⁻¹ * (z ^ (1 / α) * w) * |A₀ y| := by
        calc |U x / U y - z ^ (1 / α) - A₀ y * z ^ (1 / α) * secondOrderKernel ρ z|
            = |((U x / U y - z ^ (1 / α)) / A₀ y -
                z ^ (1 / α) * secondOrderKernel ρ z) * A₀ y| := by
              congr 1; field_simp [hAy_ne]
          _ ≤ (-ρ)⁻¹ * z ^ (1 / α + ρ) * max (z ^ (-ρ / 2)) (z ^ (-(-ρ / 2))) * |A₀ y| := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right hbz (abs_nonneg _)
          _ = (-ρ)⁻¹ * (z ^ (1 / α) * (z ^ ρ * z ^ (-ρ / 2))) * |A₀ y| := by
              rw [Real.rpow_add hz_pos, Asymptotics.max_rpow_eq_of_one_le hz1 (by linarith)]; ring
          _ = (-ρ)⁻¹ * (z ^ (1 / α) * w) * |A₀ y| := by rw [hw_prod]
      have h_ker : |A₀ y * z ^ (1 / α) * secondOrderKernel ρ z| =
          |A₀ y| * z ^ (1 / α) * ((-ρ)⁻¹ * (1 - w ^ 2)) := by
        rw [secondOrderKernel_of_ne_zero hρ.ne, hz_ρ, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hz_pos _), show (w ^ 2 - 1) / ρ = (-ρ)⁻¹ * (1 - w ^ 2)
            by field_simp [hρ.ne]; ring, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hneg_ρ.le) hw2)]
      calc |U x / U y - z ^ (1 / α)|
          ≤ |(U x / U y - z ^ (1 / α)) - A₀ y * z ^ (1 / α) * secondOrderKernel ρ z| +
              |A₀ y * z ^ (1 / α) * secondOrderKernel ρ z| := by
            simpa using abs_sub_le (U x / U y - z ^ (1 / α))
              (A₀ y * z ^ (1 / α) * secondOrderKernel ρ z) 0
        _ ≤ (-ρ)⁻¹ * (z ^ (1 / α) * w) * |A₀ y| + |A₀ y| * z ^ (1 / α) * ((-ρ)⁻¹ * (1 - w ^ 2)) :=
            add_le_add h_mul' h_ker.le
        _ = |A₀ y| * z ^ (1 / α) * (-ρ)⁻¹ * ((1 - w ^ 2) + w) := by ring
        _ ≤ astar A₀ t * z ^ (1 / α) * (-ρ)⁻¹ * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hz_pos.le _))
              (inv_nonneg.mpr hneg_ρ.le)) (by linarith [sq_nonneg w])
              (add_nonneg hw2 hw_pos.le)
              (mul_nonneg (mul_nonneg ((abs_nonneg _).trans hA_le) (Real.rpow_nonneg hz_pos.le _))
                (inv_nonneg.mpr hneg_ρ.le))
        _ = ε * z ^ (1 / α) := by dsimp only [ε]; ring
    have h_bounds := abs_le.mp h_abs
    have hz_lo : z ^ ((1 - ε) / α) ≤ z ^ (1 / α) :=
      Real.rpow_le_rpow_of_exponent_le hz1 (div_le_div_of_nonneg_right (by linarith) hα.le)
    have hz_hi : z ^ (1 / α) ≤ z ^ ((1 + ε) / α) :=
      Real.rpow_le_rpow_of_exponent_le hz1 (div_le_div_of_nonneg_right (by linarith) hα.le)
    exact ⟨(mul_le_mul_of_nonneg_left hz_lo (by linarith)).trans (by linarith [h_bounds.1]),
      (by linarith [h_bounds.2] : U x / U y ≤ (1 + ε) * z ^ (1 / α)).trans
        (mul_le_mul_of_nonneg_left hz_hi (by linarith))⟩
  refine ⟨⟨ε, hε_mem⟩, ?_⟩
  rw [potterRate_def]
  have h_sInf : sInf {ε : ℝ | 0 < ε ∧ ∀ y ≥ t, ∀ x ≥ y,
      (1 - ε) * (x / y) ^ ((1 - ε) / α) ≤ U x / U y ∧
        U x / U y ≤ (1 + ε) * (x / y) ^ ((1 + ε) / α)} ≤ ε :=
    csInf_le ⟨0, fun _ hmem ↦ hmem.1.le⟩ hε_mem
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs, one_mul] at ht_A
  have h_ast_le : astar A₀ t ≤ 2 * |A t| := by linarith [(abs_le.mp ht_A).2]
  exact h_sInf.trans ((mul_le_mul_of_nonneg_left h_ast_le (div_pos two_pos hneg_ρ).le).trans_eq
    (by ring))

end Papers.arxiv_2609_31127
