/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nahid Bayati, Fereshteh Sady,
   "Multiplicative spectral functions on some Banach function algebras", arXiv:2605.04575,
   https://arxiv.org/abs/2605.04575. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_04575/README.md.
-/

public import Papers.arxiv_2605_04575.SpectrumAndPeaking

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Spectral Dichotomies, Bishop Property Linearity, and Subgroup Extensions

This module formalizes Corollary 3.2, Lemma 3.3, Remark 3.4, Lemma 3.6, Theorem 3.7, and
Corollary 3.9 of N. Bayati and F. Sady, *Multiplicative spectral functions on some Banach
function algebras* (`arXiv:2605.04575`):

* **Corollary 3.2** (`IsUniformAlgebra.apply_eq_zero_or_eval_of_not_accPt_zero`): on a natural
  uniform algebra `A` with `A.choquetBoundary = Set.univ`, if
  `0` is not an accumulation point of `Set.range (A.toContinuousMap f)`, then
  `φ f ∈ {0, A.toContinuousMap f (associatedPoint A hA hφ)}`.
* **Lemma 3.3** (`apply_eq_zero_or_eval_of_isRealValued`): on any natural
  Banach function algebra `A`, every real-valued `f : A` satisfies
  `φ f ∈ {0, A.toContinuousMap f (associatedPoint A hA hφ)}`.
* **Remark 3.4** (`IsUniformAlgebra.eq_evalAlgHom_iff_forall_peaking_norm_eq_one`,
  `IsUniformAlgebra.isLinearMap_iff_forall_peaking_norm_eq_one`,
  `IsUniformAlgebra.peaking_apply_eq_zero_or_one_of_not_accPt_one`):
  characterization of linearity/character property via unit modulus on peaking functions at `x₀`,
  and `{0, 1}` dichotomy when `1` is not an accumulation point of `h(X)`.
* **Lemma 3.6 and Theorem 3.7** (`apply_eq_eval_of_mem_nonnegCone`,
  `apply_eq_eval_of_hasConj_mem`, `theorem_main1`):
  when `A` has the Bishop property and either `φ` is continuous or `1 ∉ span(ker φ)`,
  `φ f = A.toContinuousMap f x₀` for every `f : A` whose pointwise complex conjugate lies in `A`.
* **Corollary 3.9** (`IsUniformAlgebra.exists_algHom_extends_of_isMultiplicativeSpectralOn`):
  every multiplicative spectral function on a subgroup `G ≤ Aˣ` containing `Set.range exp` on a
  natural uniform algebra `A` with `A.choquetBoundary = Set.univ` extends to a character of `A`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2605_04575

section Helpers

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private lemma apply_algebraMap_eq (A : BanachFunctionAlgebra X)
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) (c : ℂ) :
    φ (algebraMap ℂ A c) = c := by
  have h1 : φ (algebraMap ℂ A c) ∈ spectrum ℂ (algebraMap ℂ A c) := hφ.1 _
  rw [spectrum.mem_iff] at h1
  by_contra hne
  have hunit : IsUnit (algebraMap ℂ A (φ (algebraMap ℂ A c) - c)) :=
    RingHom.isUnit_map (algebraMap ℂ A) (IsUnit.mk0 _ (sub_ne_zero.mpr hne))
  rw [map_sub] at hunit
  exact h1 hunit

private lemma exp_smul_one_eq_algebraMap (A : BanachFunctionAlgebra X) (z : ℂ) :
    NormedSpace.exp (z • (1 : A)) = algebraMap ℂ A (Complex.exp z) := by
  have heq_map : A.toContinuousMap (NormedSpace.exp (z • (1 : A))) =
      A.toContinuousMap (algebraMap ℂ A (Complex.exp z)) := by
    ext x
    change A.evalAlgHom x (NormedSpace.exp (z • (1 : A))) =
      A.toContinuousMap (algebraMap ℂ A (Complex.exp z)) x
    rw [evalAlgHom_exp]
    simp [map_smul, map_one, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul,
      Algebra.algebraMap_eq_smul_one]
  exact A.toContinuousMap_injective heq_map

end Helpers

section Cor3_2AndRem3_4

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private lemma peaking_cor_zero_aux (A : BanachFunctionAlgebra X) (hA : A.IsNatural)
    (hch : A.choquetBoundary = Set.univ)
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectral φ)
    {h : A} (hh_peak : h ∈ A.peakingFunctionsAt (associatedPoint A hA hφ))
    (hnot0 : ¬ AccPt (0 : ℂ) (𝓟 (Set.range (A.toContinuousMap h)))) :
    φ h ∈ ({0, 1} : Set ℂ) := by
  set x₀ := associatedPoint A hA hφ
  have hspec_n : ∀ n : ℕ, ∃ x : X,
      φ h = A.toContinuousMap h x * Complex.exp ((n : ℂ) * (1 - A.toContinuousMap h x)) := by
    intro n
    let e_n : A := NormedSpace.exp ((n : ℂ) • ((1 : A) - h))
    have hφ_en : φ e_n = 1 := by
      rw [associatedPoint_spec A hA hφ]
      have hhx₀ : A.toContinuousMap h x₀ = 1 := hh_peak.1
      have harg : (A.toContinuousMap ((n : ℂ) • ((1 : A) - h))) (associatedPoint A hA hφ) = 0 := by
        change (A.toContinuousMap ((n : ℂ) • ((1 : A) - h))) x₀ = 0
        simp only [map_smul, map_sub, map_one, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
          ContinuousMap.one_apply, smul_eq_mul]
        rw [hhx₀, sub_self, mul_zero]
      rw [harg, Complex.exp_zero]
    have hmem : φ (h * e_n) ∈ spectrum ℂ (h * e_n) := hφ.1 (h * e_n)
    rw [spectrum_eq_range A hA] at hmem
    obtain ⟨x, hx⟩ := hmem
    have hen_x : A.toContinuousMap e_n x =
        Complex.exp ((n : ℂ) * (1 - A.toContinuousMap h x)) := by
      change A.evalAlgHom x e_n = _
      rw [evalAlgHom_exp]
      simp [map_smul, map_sub, map_one, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
        ContinuousMap.one_apply, smul_eq_mul]
    refine ⟨x, ?_⟩
    calc φ h = φ h * φ e_n := by rw [hφ_en, mul_one]
      _ = φ (h * e_n) := (hφ.2 h e_n).symm
      _ = A.toContinuousMap (h * e_n) x := hx.symm
      _ = A.toContinuousMap h x * Complex.exp ((n : ℂ) * (1 - A.toContinuousMap h x)) := by
          rw [map_mul, ContinuousMap.mul_apply, hen_x]
  choose xn hxn using hspec_n
  let zn : ℕ → ℂ := fun n ↦ A.toContinuousMap h (xn n)
  have hzn_mem : ∀ n : ℕ, zn n ∈ Metric.closedBall (0 : ℂ) 1 := fun n ↦ by
    rcases hh_peak.2 (xn n) with hball | hone
    · exact Metric.ball_subset_closedBall hball
    · rw [mem_singleton_iff] at hone
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖A.toContinuousMap h (xn n)‖ ≤ 1
      rw [hone, norm_one]
  obtain ⟨c, hc_ball, ψ, hψ_mono, hc_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hzn_mem
  by_cases hc0 : c = 0
  · rw [hc0] at hc_lim
    rw [accPt_iff_nhds] at hnot0
    push Not at hnot0
    obtain ⟨U, hU, hU_eq⟩ := hnot0
    have hev : ∀ᶠ m : ℕ in atTop, (zn ∘ ψ) m ∈ U := hc_lim hU
    obtain ⟨m, hm⟩ := hev.exists
    have hzm0 : A.toContinuousMap h (xn (ψ m)) = 0 :=
      hU_eq ((zn ∘ ψ) m) ⟨hm, ⟨xn (ψ m), rfl⟩⟩
    left
    rw [hxn (ψ m), hzm0, zero_mul]
  · by_cases hc1 : c = 1
    · right
      have hnorm_ge1 : 1 ≤ ‖φ h‖ := by
        have h1 : Tendsto (fun k ↦ ‖zn (ψ k)‖) atTop (𝓝 ‖c‖) := hc_lim.norm
        rw [hc1, norm_one] at h1
        refine le_of_tendsto_of_tendsto h1 tendsto_const_nhds ?_
        filter_upwards with k
        have hle_exp : 1 ≤
            ‖Complex.exp ((ψ k : ℂ) * (1 - A.toContinuousMap h (xn (ψ k))))‖ := by
          rw [Complex.norm_exp]
          simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
            Complex.sub_re, Complex.one_re, zero_mul, sub_zero, Real.one_le_exp_iff]
          have hle1 : (A.toContinuousMap h (xn (ψ k))).re ≤ 1 := by
            rcases hh_peak.2 (xn (ψ k)) with hball | hone
            · rw [Metric.mem_ball, dist_zero_right] at hball
              exact (Complex.re_le_norm _).trans hball.le
            · rw [mem_singleton_iff] at hone
              rw [hone, Complex.one_re]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
        calc ‖zn (ψ k)‖
            = ‖A.toContinuousMap h (xn (ψ k))‖ * 1 := (mul_one _).symm
          _ ≤ ‖A.toContinuousMap h (xn (ψ k))‖ *
                ‖Complex.exp ((ψ k : ℂ) * (1 - A.toContinuousMap h (xn (ψ k))))‖ :=
              mul_le_mul_of_nonneg_left hle_exp (norm_nonneg _)
          _ = ‖φ h‖ := by rw [hxn (ψ k), norm_mul]
      have hnorm_le1 : ‖φ h‖ ≤ 1 := by
        have hle := norm_apply_le_eval_associatedPoint A hA hch hφ h
        have hhx₀ : A.toContinuousMap h (associatedPoint A hA hφ) = 1 := hh_peak.1
        rw [hhx₀, norm_one] at hle
        exact hle
      have hnorm1 : ‖φ h‖ = 1 := le_antisymm hnorm_le1 hnorm_ge1
      have hmem : φ h ∈ Metric.ball (0 : ℂ) 1 ∪ {1} := by
        have h1 : φ h ∈ spectrum ℂ h := hφ.1 h
        rw [spectrum_eq_range A hA] at h1
        obtain ⟨y, hy⟩ := h1
        rw [← hy]
        exact hh_peak.2 y
      rcases hmem with hball | hone
      · rw [Metric.mem_ball, dist_zero_right, hnorm1] at hball
        linarith
      · exact mem_singleton_iff.mp hone
    · exfalso
      have hc_norm_lt : ‖c‖ < 1 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hc_ball
        rcases lt_or_eq_of_le hc_ball with hlt | heq
        · exact hlt
        · exfalso
          apply hc1
          have hc_re_eq1 : c.re = 1 := by
            have hnot_re_lt : ¬ (c.re < 1) := by
              intro hre_lt
              set r₀ : ℝ := (1 - c.re) / 2
              have hr₀_pos : 0 < r₀ := div_pos (sub_pos.mpr hre_lt) two_pos
              have h_ev1 : ∀ᶠ k in atTop, ‖c‖ / 2 < ‖zn (ψ k)‖ :=
                hc_lim.norm.eventually (eventually_gt_nhds (half_lt_self (norm_pos_iff.mpr hc0)))
              have h_ev2 : ∀ᶠ k in atTop, r₀ < 1 - (zn (ψ k)).re :=
                (tendsto_const_nhds.sub
                  (Complex.continuous_re.continuousAt.tendsto.comp hc_lim)).eventually
                  (eventually_gt_nhds (half_lt_self (sub_pos.mpr hre_lt)))
              have h_blowup : Tendsto (fun k : ℕ ↦ (‖c‖ / 2) * Real.exp ((k : ℝ) * r₀))
                  atTop atTop :=
                Tendsto.const_mul_atTop (div_pos (norm_pos_iff.mpr hc0) two_pos)
                  (Real.tendsto_exp_atTop.comp
                    (tendsto_natCast_atTop_atTop.atTop_mul_const hr₀_pos))
              obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ :=
                ((h_ev1.and h_ev2).and (h_blowup.eventually_gt_atTop ‖φ h‖)).exists
              have hψ_ge : (k : ℝ) ≤ (ψ k : ℝ) := Nat.cast_le.mpr (hψ_mono.id_le k)
              have hbound : (‖c‖ / 2) * Real.exp ((k : ℝ) * r₀) ≤ ‖φ h‖ := by
                rw [hxn (ψ k), norm_mul, Complex.norm_exp]
                simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
                  Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
                have hexp_ge : Real.exp ((k : ℝ) * r₀) ≤
                    Real.exp ((ψ k : ℝ) * (1 - (zn (ψ k)).re)) :=
                  Real.exp_le_exp.mpr (by nlinarith)
                exact mul_le_mul hk1.le hexp_ge (Real.exp_nonneg _) (norm_nonneg _)
              linarith
            linarith [Complex.re_le_norm c]
          have hsq : c.re * c.re + c.im * c.im = 1 := by
            have h1 : ‖c‖ ^ 2 = 1 := by rw [heq]; ring
            rwa [Complex.sq_norm, Complex.normSq_apply] at h1
          rw [hc_re_eq1] at hsq
          have him0 : c.im = 0 := by nlinarith
          exact Complex.ext hc_re_eq1 him0
      have hcre_lt : c.re < 1 := (Complex.re_le_norm c).trans_lt hc_norm_lt
      set r : ℝ := min (‖c‖ / 2) ((1 - c.re) / 2)
      have hr_pos : 0 < r := lt_min (div_pos (norm_pos_iff.mpr hc0) two_pos)
        (div_pos (sub_pos.mpr hcre_lt) two_pos)
      have h_ev1 : ∀ᶠ k in atTop, r < ‖zn (ψ k)‖ := by
        have hlt : r < ‖c‖ := (min_le_left _ _).trans_lt (half_lt_self (norm_pos_iff.mpr hc0))
        exact hc_lim.norm.eventually (eventually_gt_nhds hlt)
      have h_ev2 : ∀ᶠ k in atTop, r < 1 - (zn (ψ k)).re := by
        have hlt : r < 1 - c.re :=
          (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hcre_lt))
        have hre_lim : Tendsto (fun k ↦ 1 - (zn (ψ k)).re) atTop (𝓝 (1 - c.re)) :=
          tendsto_const_nhds.sub (Complex.continuous_re.continuousAt.tendsto.comp hc_lim)
        exact hre_lim.eventually (eventually_gt_nhds hlt)
      have h_blowup : Tendsto (fun k : ℕ ↦ r * Real.exp ((k : ℝ) * r)) atTop atTop :=
        Tendsto.const_mul_atTop hr_pos
          (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hr_pos))
      obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ :=
        ((h_ev1.and h_ev2).and (h_blowup.eventually_gt_atTop ‖φ h‖)).exists
      have hψ_ge : (k : ℝ) ≤ (ψ k : ℝ) := Nat.cast_le.mpr (hψ_mono.id_le k)
      have hbound : r * Real.exp ((k : ℝ) * r) ≤ ‖φ h‖ := by
        rw [hxn (ψ k), norm_mul, Complex.norm_exp]
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
        have hexp_ge : Real.exp ((k : ℝ) * r) ≤
            Real.exp ((ψ k : ℝ) * (1 - (zn (ψ k)).re)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul hk1.le hexp_ge (Real.exp_nonneg _) (norm_nonneg _)
      linarith

/-- **Corollary 3.2**: under the hypotheses of Proposition 3.1(iii), if
`0` is not an accumulation point of `Set.range (A.toContinuousMap f)`, then
`φ f ∈ {0, A.toContinuousMap f (associatedPoint A hA hφ)}`. -/
theorem IsUniformAlgebra.apply_eq_zero_or_eval_of_not_accPt_zero
    (A : BanachFunctionAlgebra X) (hA : A.IsNatural) (hUnif : A.IsUniformAlgebra)
    (hch : A.choquetBoundary = Set.univ) {φ : A → ℂ}
    (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) (f : A)
    (hnot0 : ¬ AccPt (0 : ℂ) (𝓟 (Set.range (A.toContinuousMap f)))) :
    φ f ∈ ({0, A.toContinuousMap f (associatedPoint A hA hφ)} : Set ℂ) := by
  set x₀ := associatedPoint A hA hφ
  by_cases hfx₀ : A.toContinuousMap f x₀ = 0
  · left
    have hle := norm_apply_le_eval_associatedPoint A hA hch hφ f
    rw [hfx₀, norm_zero] at hle
    exact norm_le_zero_iff.mp hle
  · set c : ℂ := A.toContinuousMap f x₀
    let ftilde : A := c⁻¹ • f
    have hftilde_x₀ : A.toContinuousMap ftilde x₀ = 1 := by
      simp only [ftilde, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hfx₀
    have hftilde_x₀_ne : A.toContinuousMap ftilde x₀ ≠ 0 := by rw [hftilde_x₀]; exact one_ne_zero
    have hx₀_ch : x₀ ∈ A.choquetBoundary := by simp [hch]
    obtain ⟨k, ⟨hk_peak, ⟨w, rfl⟩⟩, hfk_peak⟩ :=
      BanachFunctionAlgebra.IsUniformAlgebra.exists_peaking_exp_mul_peaking
        A hUnif hx₀_ch ftilde hftilde_x₀_ne
    simp only [hftilde_x₀, inv_one, one_smul] at hfk_peak
    let h : A := ftilde * NormedSpace.exp w
    have hnot0_h : ¬ AccPt (0 : ℂ) (𝓟 (Set.range (A.toContinuousMap h))) := by
      intro hacc
      rw [accPt_iff_nhds] at hacc
      have hk_apply : ∀ x : X,
          A.toContinuousMap (NormedSpace.exp w) x =
            Complex.exp (A.toContinuousMap w x) := fun x ↦ by
        change A.evalAlgHom x (NormedSpace.exp w) = _
        rw [evalAlgHom_exp]
      have hcont_re : Continuous (fun y : X ↦ Real.exp (A.toContinuousMap w y).re) :=
        Real.continuous_exp.comp (Complex.continuous_re.comp (A.toContinuousMap w).continuous)
      obtain ⟨y_min, _, hy_min⟩ :=
        isCompact_univ.exists_isMinOn ⟨x₀, mem_univ x₀⟩ hcont_re.continuousOn
      set m : ℝ := Real.exp (A.toContinuousMap w y_min).re
      have hm_pos : 0 < m := Real.exp_pos _
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hfx₀
      apply hnot0
      rw [accPt_iff_nhds]
      intro U hU
      obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨z, ⟨hz_ball, y, hy⟩, hz_ne⟩ := hacc (Metric.ball (0 : ℂ) (ε * m / ‖c‖))
        (Metric.ball_mem_nhds 0 (by positivity))
      subst hy
      rw [Metric.mem_ball, dist_zero_right] at hz_ball
      have hhy : A.toContinuousMap h y =
          c⁻¹ * A.toContinuousMap f y * Complex.exp (A.toContinuousMap w y) := by
        simp only [h, ftilde, map_mul, map_smul, ContinuousMap.mul_apply,
          ContinuousMap.smul_apply, smul_eq_mul, hk_apply y]
      have hfy_ne : A.toContinuousMap f y ≠ 0 := by
        intro hfy0
        apply hz_ne
        rw [hhy, hfy0, mul_zero, zero_mul]
      have hm_le : m ≤ ‖Complex.exp (A.toContinuousMap w y)‖ := by
        rw [Complex.norm_exp]
        exact hy_min (mem_univ y)
      have hnorm_fy : ‖A.toContinuousMap f y‖ < ε := by
        have h1 : ‖A.toContinuousMap h y‖ =
            ‖c‖⁻¹ * ‖A.toContinuousMap f y‖ * ‖Complex.exp (A.toContinuousMap w y)‖ := by
          rw [hhy, norm_mul, norm_mul, norm_inv]
        rw [h1] at hz_ball
        have h2 : ‖c‖⁻¹ * ‖A.toContinuousMap f y‖ * m ≤
            ‖c‖⁻¹ * ‖A.toContinuousMap f y‖ * ‖Complex.exp (A.toContinuousMap w y)‖ :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
        have h3 : ‖c‖⁻¹ * ‖A.toContinuousMap f y‖ * m < ε * m / ‖c‖ := h2.trans_lt hz_ball
        have h4 : ‖A.toContinuousMap f y‖ * m < ε * m := by
          have : ‖c‖ * (‖c‖⁻¹ * ‖A.toContinuousMap f y‖ * m) < ‖c‖ * (ε * m / ‖c‖) :=
            mul_lt_mul_of_pos_left h3 hc_pos
          have hl : ‖c‖ * (‖c‖⁻¹ * ‖A.toContinuousMap f y‖ * m) =
              ‖A.toContinuousMap f y‖ * m := by
            calc ‖c‖ * (‖c‖⁻¹ * ‖A.toContinuousMap f y‖ * m)
                = (‖c‖ * ‖c‖⁻¹) * ‖A.toContinuousMap f y‖ * m := by ring
              _ = 1 * ‖A.toContinuousMap f y‖ * m := by rw [mul_inv_cancel₀ hc_pos.ne']
              _ = ‖A.toContinuousMap f y‖ * m := by ring
          rw [hl, mul_div_cancel₀ _ hc_pos.ne'] at this
          exact this
        exact (mul_lt_mul_iff_of_pos_right hm_pos).mp h4
      exact ⟨A.toContinuousMap f y,
        ⟨hball_sub (by rwa [Metric.mem_ball, dist_zero_right]), ⟨y, rfl⟩⟩, hfy_ne⟩
    have hφ_k : φ (NormedSpace.exp w) = 1 := by
      rw [associatedPoint_spec A hA hφ w]
      have hkx₀ : A.toContinuousMap (NormedSpace.exp w) x₀ = 1 := hk_peak.1
      change A.evalAlgHom x₀ (NormedSpace.exp w) = 1 at hkx₀
      rw [evalAlgHom_exp] at hkx₀
      exact hkx₀
    have hφ_c : φ (algebraMap ℂ A c) = c := apply_algebraMap_eq A hφ c
    have hφ_f : φ f = c * φ h := by
      calc φ f = φ (algebraMap ℂ A c * ftilde) := by
            congr 1
            simp only [ftilde, Algebra.smul_def, ← mul_assoc, ← map_mul,
              mul_inv_cancel₀ hfx₀, map_one, one_mul]
        _ = φ (algebraMap ℂ A c) * φ ftilde := hφ.2 _ _
        _ = c * (φ ftilde * φ (NormedSpace.exp w)) := by rw [hφ_c, hφ_k, mul_one]
        _ = c * φ h := by rw [← hφ.2 ftilde (NormedSpace.exp w)]
    rcases peaking_cor_zero_aux A hA hch hφ hfk_peak hnot0_h with h0 | h1
    · left
      rw [hφ_f, h0, mul_zero]
    · right
      rw [hφ_f, h1, mul_one]
      simp

/-- **Remark 3.4, first statement**: on a natural uniform algebra `A` with
`A.choquetBoundary = Set.univ`, a multiplicative spectral function `φ : A → ℂ` equals
`A.evalAlgHom (associatedPoint A hA hφ)` if and only if `‖φ h‖ = 1` for every peaking function
`h ∈ A.peakingFunctionsAt (associatedPoint A hA hφ)`. -/
theorem IsUniformAlgebra.eq_evalAlgHom_iff_forall_peaking_norm_eq_one
    (A : BanachFunctionAlgebra X) (hA : A.IsNatural) (hUnif : A.IsUniformAlgebra)
    (hch : A.choquetBoundary = Set.univ) {φ : A → ℂ}
    (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) :
    φ = A.evalAlgHom (associatedPoint A hA hφ) ↔
      ∀ h ∈ A.peakingFunctionsAt (associatedPoint A hA hφ), ‖φ h‖ = 1 := by
  set x₀ := associatedPoint A hA hφ
  refine ⟨fun h_eq h hh ↦ ?_, fun h_norm ↦ ?_⟩
  · rw [h_eq, BanachFunctionAlgebra.evalAlgHom_apply, hh.1, norm_one]
  · ext f
    rw [BanachFunctionAlgebra.evalAlgHom_apply]
    by_cases hfx₀ : A.toContinuousMap f x₀ = 0
    · have hle := norm_apply_le_eval_associatedPoint A hA hch hφ f
      rw [hfx₀, norm_zero] at hle
      exact (norm_le_zero_iff.mp hle).trans hfx₀.symm
    · set c : ℂ := A.toContinuousMap f x₀
      let ftilde : A := c⁻¹ • f
      have hftilde_x₀ : A.toContinuousMap ftilde x₀ = 1 := by
        simp only [ftilde, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
        exact inv_mul_cancel₀ hfx₀
      have hftilde_x₀_ne : A.toContinuousMap ftilde x₀ ≠ 0 := by rw [hftilde_x₀]; exact one_ne_zero
      have hx₀_ch : x₀ ∈ A.choquetBoundary := by simp [hch]
      obtain ⟨g, ⟨hg_peak, ⟨w, rfl⟩⟩, hfg_peak⟩ :=
        BanachFunctionAlgebra.IsUniformAlgebra.exists_peaking_exp_mul_peaking
          A hUnif hx₀_ch ftilde hftilde_x₀_ne
      simp only [hftilde_x₀, inv_one, one_smul] at hfg_peak
      have hφ_g : φ (NormedSpace.exp w) = 1 := by
        rw [associatedPoint_spec A hA hφ w]
        have hgx₀ : A.toContinuousMap (NormedSpace.exp w) x₀ = 1 := hg_peak.1
        change A.evalAlgHom x₀ (NormedSpace.exp w) = 1 at hgx₀
        rw [evalAlgHom_exp] at hgx₀
        exact hgx₀
      have hnorm_fg : ‖φ (ftilde * NormedSpace.exp w)‖ = 1 := h_norm _ hfg_peak
      have hmem_spec : φ (ftilde * NormedSpace.exp w) ∈ Metric.ball (0 : ℂ) 1 ∪ {1} := by
        have h1 : φ (ftilde * NormedSpace.exp w) ∈ spectrum ℂ (ftilde * NormedSpace.exp w) :=
          hφ.1 _
        rw [spectrum_eq_range A hA] at h1
        obtain ⟨y, hy⟩ := h1
        rw [← hy]
        exact hfg_peak.2 y
      have hφ_fg : φ (ftilde * NormedSpace.exp w) = 1 := by
        rcases hmem_spec with hball | hone
        · rw [Metric.mem_ball, dist_zero_right, hnorm_fg] at hball
          linarith
        · exact mem_singleton_iff.mp hone
      have hφ_ftilde : φ ftilde = 1 := by
        rw [hφ.2 ftilde (NormedSpace.exp w), hφ_g, mul_one] at hφ_fg
        exact hφ_fg
      have hφ_c : φ (algebraMap ℂ A c) = c := apply_algebraMap_eq A hφ c
      calc φ f = φ (algebraMap ℂ A c * ftilde) := by
            congr 1
            simp only [ftilde, Algebra.smul_def, ← mul_assoc, ← map_mul,
              mul_inv_cancel₀ hfx₀, map_one, one_mul]
        _ = φ (algebraMap ℂ A c) * φ ftilde := hφ.2 _ _
        _ = c * 1 := by rw [hφ_c, hφ_ftilde]
        _ = A.toContinuousMap f x₀ := mul_one c

/-- **Remark 3.4, linearity equivalence**: on a natural uniform algebra `A`
with `A.choquetBoundary = Set.univ`, a multiplicative spectral function `φ : A → ℂ` is `ℂ`-linear
if and only if `‖φ h‖ = 1` for all `h ∈ A.peakingFunctionsAt (associatedPoint A hA hφ)`. -/
theorem IsUniformAlgebra.isLinearMap_iff_forall_peaking_norm_eq_one
    (A : BanachFunctionAlgebra X) (hA : A.IsNatural) (hUnif : A.IsUniformAlgebra)
    (hch : A.choquetBoundary = Set.univ) {φ : A → ℂ}
    (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) :
    IsLinearMap ℂ φ ↔
      ∀ h ∈ A.peakingFunctionsAt (associatedPoint A hA hφ), ‖φ h‖ = 1 := by
  rw [← IsUniformAlgebra.eq_evalAlgHom_iff_forall_peaking_norm_eq_one A hA hUnif hch hφ]
  refine ⟨fun hlin ↦ ?_, fun heq ↦ ?_⟩
  · let ψ : A →ₐ[ℂ] ℂ :=
      { toFun := φ
        map_one' := hφ.isMultiplicativeSpectralOn_top.apply_one
        map_mul' := hφ.2
        map_zero' := by simpa using hlin.map_smul (0 : ℂ) (1 : A)
        map_add' := hlin.map_add
        commutes' := fun c ↦ apply_algebraMap_eq A hφ c }
    obtain ⟨y, hy⟩ := hA ψ
    have hy_eq : y = associatedPoint A hA hφ := by
      refine associatedPoint_unique A hA hφ fun f ↦ ?_
      have hψ_eq : ψ = A.evalAlgHom y := by
        ext u
        exact hy u
      change ψ (NormedSpace.exp f) = Complex.exp (A.toContinuousMap f y)
      rw [hψ_eq, evalAlgHom_exp]
    ext f
    rw [BanachFunctionAlgebra.evalAlgHom_apply, ← hy_eq]
    exact hy f
  · rw [heq]
    exact (A.evalAlgHom (associatedPoint A hA hφ)).toLinearMap.isLinear

/-- **Remark 3.4, second statement**: if `A` is a natural uniform algebra on `X`,
`φ : A → ℂ` is multiplicative spectral, and
`h ∈ A.peakingFunctionsAt (associatedPoint A hA hφ)` is such that `1` is not an accumulation point
of `Set.range (A.toContinuousMap h)`, then `φ h ∈ {0, 1}`. -/
theorem IsUniformAlgebra.peaking_apply_eq_zero_or_one_of_not_accPt_one
    (A : BanachFunctionAlgebra X) (hA : A.IsNatural) (hUnif : A.IsUniformAlgebra)
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectral φ)
    {h : A} (hh_peak : h ∈ A.peakingFunctionsAt (associatedPoint A hA hφ))
    (hnot1 : ¬ AccPt (1 : ℂ) (𝓟 (Set.range (A.toContinuousMap h)))) :
    φ h ∈ ({0, 1} : Set ℂ) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  set x₀ := associatedPoint A hA hφ
  have hh_norm_le1 : ‖h‖ ≤ 1 := by
    rw [hUnif h]
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
    rcases hh_peak.2 x with hball | hone
    · rw [Metric.mem_ball, dist_zero_right] at hball
      exact hball.le
    · rw [mem_singleton_iff] at hone
      rw [hone, norm_one]
  have hspec_n : ∀ k : ℕ, ∃ x : X,
      φ h = A.toContinuousMap h x *
        (((k : ℂ) + 1 + (k : ℂ) * A.toContinuousMap h x) / (2 * (k : ℂ) + 1)) ^ (k + 1) := by
    intro k
    let n : ℕ := k + 1
    let r_n : ℝ := (k : ℝ) / ((k : ℝ) + 1)
    have hr_nonneg : 0 ≤ r_n := by positivity
    have hr_lt1 : r_n < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    let u_n : A := (1 : A) + (r_n : ℂ) • h
    have hu_ball : u_n ∈ Metric.ball (1 : A) 1 := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : u_n - 1 = (r_n : ℂ) • h := by simp [u_n]
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
      calc r_n * ‖h‖ ≤ r_n * 1 := mul_le_mul_of_nonneg_left hh_norm_le1 hr_nonneg
        _ < 1 := by linarith
    have hu_exp : u_n ∈ Set.range (NormedSpace.exp : A → A) :=
      ⟨NormedSpace.log u_n, NormedSpace.exp_log_of_mem_ball hu_ball⟩
    obtain ⟨w, hw⟩ := hu_exp
    have hux₀ : A.toContinuousMap u_n x₀ = ((2 * (k : ℂ) + 1) / ((k : ℂ) + 1)) := by
      have hhx₀ : A.toContinuousMap h x₀ = 1 := hh_peak.1
      simp only [u_n, r_n, map_add, map_one, map_smul, ContinuousMap.add_apply,
        ContinuousMap.one_apply, ContinuousMap.smul_apply, hhx₀, smul_eq_mul, mul_one]
      push_cast
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      field_simp [hk1]
      ring
    have hφ_un : φ u_n = (2 * (k : ℂ) + 1) / ((k : ℂ) + 1) := by
      rw [← hw, associatedPoint_spec A hA hφ w]
      have hwx₀ : Complex.exp (A.toContinuousMap w x₀) =
          A.toContinuousMap (NormedSpace.exp w) x₀ := by
        change _ = A.evalAlgHom x₀ (NormedSpace.exp w)
        rw [evalAlgHom_exp]
      rw [hwx₀, hw, hux₀]
    have hφ_un_pow : φ (u_n ^ n) = ((2 * (k : ℂ) + 1) / ((k : ℂ) + 1)) ^ n := by
      have hpow : ∀ m : ℕ, φ (u_n ^ m) = (φ u_n) ^ m := by
        intro m
        induction m with
        | zero =>
          rw [pow_zero, pow_zero]
          exact hφ.isMultiplicativeSpectralOn_top.apply_one
        | succ m ih =>
          rw [pow_succ, pow_succ, hφ.2, ih]
      rw [hpow n, hφ_un]
    have hmem : φ (h * u_n ^ n) ∈ spectrum ℂ (h * u_n ^ n) := hφ.1 _
    rw [spectrum_eq_range A hA] at hmem
    obtain ⟨x, hx⟩ := hmem
    have hpow_ne : (((2 * (k : ℂ) + 1) / ((k : ℂ) + 1)) ^ n) ≠ 0 := by
      refine pow_ne_zero n (div_ne_zero ?_ ?_)
      · exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
      · exact_mod_cast Nat.succ_ne_zero k
    have hux : A.toContinuousMap u_n x =
        ((k : ℂ) + 1 + (k : ℂ) * A.toContinuousMap h x) / ((k : ℂ) + 1) := by
      simp only [u_n, r_n, map_add, map_one, map_smul, ContinuousMap.add_apply,
        ContinuousMap.one_apply, ContinuousMap.smul_apply, smul_eq_mul]
      push_cast
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      field_simp [hk1]
    refine ⟨x, ?_⟩
    have heq1 : φ h * ((2 * (k : ℂ) + 1) / ((k : ℂ) + 1)) ^ n =
        A.toContinuousMap h x *
          (((k : ℂ) + 1 + (k : ℂ) * A.toContinuousMap h x) / ((k : ℂ) + 1)) ^ n := by
      rw [← hφ_un_pow, ← hφ.2 h (u_n ^ n), ← hx, map_mul, map_pow,
        ContinuousMap.mul_apply, ContinuousMap.pow_apply, hux]
    have hdiv_eq :
        (((k : ℂ) + 1 + (k : ℂ) * A.toContinuousMap h x) / ((k : ℂ) + 1)) /
          ((2 * (k : ℂ) + 1) / ((k : ℂ) + 1)) =
        ((k : ℂ) + 1 + (k : ℂ) * A.toContinuousMap h x) / (2 * (k : ℂ) + 1) := by
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have h2k1 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
      field_simp [hk1, h2k1]
    calc φ h = (φ h * ((2 * (k : ℂ) + 1) / ((k : ℂ) + 1)) ^ n) /
            ((2 * (k : ℂ) + 1) / ((k : ℂ) + 1)) ^ n :=
          (mul_div_cancel_right₀ _ hpow_ne).symm
      _ = (A.toContinuousMap h x *
            (((k : ℂ) + 1 + (k : ℂ) * A.toContinuousMap h x) / ((k : ℂ) + 1)) ^ n) /
            ((2 * (k : ℂ) + 1) / ((k : ℂ) + 1)) ^ n := by rw [heq1]
      _ = A.toContinuousMap h x *
            ((((k : ℂ) + 1 + (k : ℂ) * A.toContinuousMap h x) / ((k : ℂ) + 1)) /
              ((2 * (k : ℂ) + 1) / ((k : ℂ) + 1))) ^ n := by
          rw [mul_div_assoc, ← div_pow]
      _ = A.toContinuousMap h x *
            (((k : ℂ) + 1 + (k : ℂ) * A.toContinuousMap h x) / (2 * (k : ℂ) + 1)) ^ (k + 1) := by
          rw [hdiv_eq]
  choose xk hxk using hspec_n
  let zk : ℕ → ℂ := fun k ↦ A.toContinuousMap h (xk k)
  have hzk_mem : ∀ k : ℕ, zk k ∈ Metric.closedBall (0 : ℂ) 1 := fun k ↦ by
    rcases hh_peak.2 (xk k) with hball | hone
    · exact Metric.ball_subset_closedBall hball
    · rw [mem_singleton_iff] at hone
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖A.toContinuousMap h (xk k)‖ ≤ 1
      rw [hone, norm_one]
  obtain ⟨c, hc_ball, ψ, hψ_mono, hc_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hzk_mem
  by_cases hc1 : c = 1
  · rw [hc1] at hc_lim
    rw [accPt_iff_nhds] at hnot1
    push Not at hnot1
    obtain ⟨U, hU, hU_eq⟩ := hnot1
    have hev : ∀ᶠ m in atTop, (zk ∘ ψ) m ∈ U := hc_lim hU
    obtain ⟨m, hm⟩ := hev.exists
    have hzm1 : A.toContinuousMap h (xk (ψ m)) = 1 :=
      hU_eq ((zk ∘ ψ) m) ⟨hm, ⟨xk (ψ m), rfl⟩⟩
    right
    have h2m1 : (2 * ((ψ m : ℂ)) + 1) ≠ 0 := by
      exact_mod_cast (show 2 * ψ m + 1 ≠ 0 by omega)
    rw [hxk (ψ m), hzm1, mul_one, one_mul]
    have hfrac1 : ((ψ m : ℂ) + 1 + (ψ m : ℂ)) / (2 * (ψ m : ℂ) + 1) = 1 := by
      rw [div_eq_iff h2m1]
      ring
    rw [hfrac1, one_pow]
    simp
  · left
    have hhalf_lt1 : ‖(1 + c) / 2‖ < 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hc_ball
      have hc_re_lt1 : c.re < 1 := by
        rcases lt_or_eq_of_le ((Complex.re_le_norm c).trans hc_ball) with hlt | heq
        · exact hlt
        · exfalso
          apply hc1
          have hsq : c.re * c.re + c.im * c.im ≤ 1 := by
            have h1 : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
            rwa [Complex.sq_norm, Complex.normSq_apply] at h1
          rw [heq] at hsq
          have him0 : c.im = 0 := by nlinarith
          exact Complex.ext heq him0
      have hsq : ‖1 + c‖ ^ 2 < 4 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
          Complex.add_im, Complex.one_im, zero_add]
        have hzsq : c.re * c.re + c.im * c.im ≤ 1 := by
          have h1 : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
          rwa [Complex.sq_norm, Complex.normSq_apply] at h1
        nlinarith
      have hnorm_lt2 : ‖1 + c‖ < 2 := by nlinarith [norm_nonneg (1 + c)]
      rw [norm_div, Complex.norm_ofNat]
      linarith
    let q : ℕ → ℂ := fun k ↦
      (((k : ℂ) + 1 + (k : ℂ) * zk k) / (2 * (k : ℂ) + 1))
    have hq_lim : Tendsto (fun m ↦ q (ψ m)) atTop (𝓝 ((1 + c) / 2)) := by
      have ha_lim : Tendsto (fun k : ℕ ↦ ((k : ℂ) + 1) / (2 * (k : ℂ) + 1)) atTop
          (𝓝 (1 / 2 : ℂ)) := by
        have hreal : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) atTop
            (𝓝 (1 / 2 : ℝ)) := by
          have heq : (fun k : ℕ ↦ ((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) =
              fun k : ℕ ↦ 1 / 2 + (1 / 2) * (1 / (2 * (k : ℝ) + 1)) := by
            ext k
            have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hne]
            ring
          rw [heq]
          have h0 : Tendsto (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
        have hcomp := (Complex.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp hreal
        simpa [Function.comp_def] using hcomp
      have hb_lim : Tendsto (fun k : ℕ ↦ (k : ℂ) / (2 * (k : ℂ) + 1)) atTop
          (𝓝 (1 / 2 : ℂ)) := by
        have hreal : Tendsto (fun k : ℕ ↦ (k : ℝ) / (2 * (k : ℝ) + 1)) atTop
            (𝓝 (1 / 2 : ℝ)) := by
          have heq : (fun k : ℕ ↦ (k : ℝ) / (2 * (k : ℝ) + 1)) =
              fun k : ℕ ↦ 1 / 2 - (1 / 2) * (1 / (2 * (k : ℝ) + 1)) := by
            ext k
            have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hne]
            ring
          rw [heq]
          have h0 : Tendsto (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
        have hcomp := (Complex.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp hreal
        simpa [Function.comp_def] using hcomp
      have heq_q : (fun m ↦ q (ψ m)) = fun m ↦
          (((ψ m : ℂ) + 1) / (2 * (ψ m : ℂ) + 1)) +
            ((ψ m : ℂ) / (2 * (ψ m : ℂ) + 1)) * zk (ψ m) := by
        ext m
        dsimp [q]
        ring
      rw [heq_q]
      have hlim2 := (ha_lim.comp hψ_mono.tendsto_atTop).add
        ((hb_lim.comp hψ_mono.tendsto_atTop).mul hc_lim)
      have hval : (1 / 2 : ℂ) + (1 / 2 : ℂ) * c = (1 + c) / 2 := by ring
      rwa [hval] at hlim2
    set s : ℝ := (‖(1 + c) / 2‖ + 1) / 2
    have hs_nonneg : 0 ≤ s := by positivity
    have hs_lt1 : s < 1 := by dsimp [s]; linarith
    have h_ev_s : ∀ᶠ m in atTop, ‖q (ψ m)‖ ≤ s := by
      have hlt : ‖(1 + c) / 2‖ < s := by dsimp [s]; linarith
      exact (hq_lim.norm.eventually (eventually_lt_nhds hlt)).mono fun _ h ↦ h.le
    have h_tendsto_zero : Tendsto (fun _ : ℕ ↦ φ h) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_pow_atTop_nhds_zero_of_lt_one hs_nonneg hs_lt1)
      filter_upwards [h_ev_s] with m hm_s
      rw [hxk (ψ m), norm_mul, norm_pow]
      have hz_le1 : ‖zk (ψ m)‖ ≤ 1 := by
        have hm := hzk_mem (ψ m)
        rwa [Metric.mem_closedBall, dist_zero_right] at hm
      have hpow_le : ‖q (ψ m)‖ ^ (ψ m + 1) ≤ s ^ m := by
        calc ‖q (ψ m)‖ ^ (ψ m + 1)
            ≤ s ^ (ψ m + 1) := pow_le_pow_left₀ (norm_nonneg _) hm_s _
          _ ≤ s ^ m := pow_le_pow_of_le_one hs_nonneg hs_lt1.le
              ((hψ_mono.id_le m).trans (Nat.le_succ _))
      calc ‖A.toContinuousMap h (xk (ψ m))‖ * ‖q (ψ m)‖ ^ (ψ m + 1)
          ≤ 1 * s ^ m := mul_le_mul hz_le1 hpow_le (by positivity) zero_le_one
        _ = s ^ m := one_mul _
    exact tendsto_nhds_unique tendsto_const_nhds h_tendsto_zero

end Cor3_2AndRem3_4

section Lem3_3AndThm3_7AndCor3_9

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- **Lemma 3.3**: for a multiplicative spectral function `φ : A → ℂ` on
a natural Banach function algebra `A` on `X` and every real-valued `f : A`
(`∀ x : X, (A.toContinuousMap f x).im = 0`), we have
`φ f ∈ {0, A.toContinuousMap f (associatedPoint A hA hφ)}`. -/
theorem apply_eq_zero_or_eval_of_isRealValued (A : BanachFunctionAlgebra X) (hA : A.IsNatural)
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) (f : A)
    (hf_real : ∀ x : X, (A.toContinuousMap f x).im = 0) :
    φ f ∈ ({0, A.toContinuousMap f (associatedPoint A hA hφ)} : Set ℂ) := by
  by_cases hφf0 : φ f = 0
  · exact Or.inl hφf0
  · right
    set x₀ := associatedPoint A hA hφ
    have hφf_mem : φ f ∈ Set.range (A.toContinuousMap f) := by
      rw [← spectrum_eq_range A hA]
      exact hφ.1 f
    obtain ⟨y0, hy0⟩ := hφf_mem
    have hφf_im : (φ f).im = 0 := by
      rw [← hy0]
      exact hf_real y0
    set r : ℝ := (φ f).re
    have hr_ne : r ≠ 0 := fun hr0 ↦ hφf0 (Complex.ext hr0 hφf_im)
    have hφf_eq_r : φ f = (r : ℂ) := Complex.ext rfl hφf_im
    let z_elem : A := (1 : A) + Complex.I • f
    have h1_mem : φ z_elem ∈ Set.range (A.toContinuousMap z_elem) := by
      rw [← spectrum_eq_range A hA]
      exact hφ.1 z_elem
    obtain ⟨y1, hy1⟩ := h1_mem
    set α : ℝ := (A.toContinuousMap f y1).re
    have hφ_z : φ z_elem = 1 + Complex.I * (α : ℂ) := by
      rw [← hy1]
      simp only [z_elem, map_add, map_one, map_smul, ContinuousMap.add_apply,
        ContinuousMap.one_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have hfy1 : A.toContinuousMap f y1 = (α : ℂ) := Complex.ext rfl (hf_real y1)
      rw [hfy1]
    have h2_mem : φ (f * z_elem) ∈ Set.range (A.toContinuousMap (f * z_elem)) := by
      rw [← spectrum_eq_range A hA]
      exact hφ.1 (f * z_elem)
    obtain ⟨y2, hy2⟩ := h2_mem
    set β : ℝ := (A.toContinuousMap f y2).re
    have hφ_fz : φ (f * z_elem) = (β : ℂ) * (1 + Complex.I * (β : ℂ)) := by
      rw [← hy2]
      simp only [z_elem, map_mul, map_add, map_one, map_smul, ContinuousMap.mul_apply,
        ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have hfy2 : A.toContinuousMap f y2 = (β : ℂ) := Complex.ext rfl (hf_real y2)
      rw [hfy2]
    have hmul1 : (r : ℂ) * (1 + Complex.I * (α : ℂ)) = (β : ℂ) * (1 + Complex.I * (β : ℂ)) := by
      rw [← hφf_eq_r, ← hφ_z, ← hφ_fz, hφ.2]
    have hre1 := congrArg Complex.re hmul1
    have him1 := congrArg Complex.im hmul1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.one_re, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero, mul_one,
      Complex.mul_im, Complex.add_im, Complex.one_im, Complex.I_im, one_mul, zero_add]
      at hre1 him1
    have hα_eq_r : α = r := by
      rw [← hre1] at him1
      have h1 : r * (α - r) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hr_ne)
    rw [hα_eq_r] at hφ_z
    have h3_mem : φ (NormedSpace.exp f * z_elem) ∈
        Set.range (A.toContinuousMap (NormedSpace.exp f * z_elem)) := by
      rw [← spectrum_eq_range A hA]
      exact hφ.1 (NormedSpace.exp f * z_elem)
    obtain ⟨y3, hy3⟩ := h3_mem
    set γ : ℝ := (A.toContinuousMap f y3).re
    have hφ_efz : φ (NormedSpace.exp f * z_elem) =
        (Real.exp γ : ℂ) * (1 + Complex.I * (γ : ℂ)) := by
      rw [← hy3]
      simp only [z_elem, map_mul, map_add, map_one, map_smul, ContinuousMap.mul_apply,
        ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have hexp_y3 : A.toContinuousMap (NormedSpace.exp f) y3 = (Real.exp γ : ℂ) := by
        change A.evalAlgHom y3 (NormedSpace.exp f) = _
        rw [evalAlgHom_exp]
        have hfy3 : A.toContinuousMap f y3 = (γ : ℂ) := Complex.ext rfl (hf_real y3)
        rw [hfy3, Complex.ofReal_exp]
      have hfy3 : A.toContinuousMap f y3 = (γ : ℂ) := Complex.ext rfl (hf_real y3)
      rw [hexp_y3, hfy3]
    set s : ℝ := (A.toContinuousMap f x₀).re
    have hfx₀_eq_s : A.toContinuousMap f x₀ = (s : ℂ) := Complex.ext rfl (hf_real x₀)
    have hφ_ef : φ (NormedSpace.exp f) = (Real.exp s : ℂ) := by
      rw [associatedPoint_spec A hA hφ f, hfx₀_eq_s, Complex.ofReal_exp]
    have hmul2 : (Real.exp s : ℂ) * (1 + Complex.I * (r : ℂ)) =
        (Real.exp γ : ℂ) * (1 + Complex.I * (γ : ℂ)) := by
      rw [← hφ_ef, ← hφ_z, ← hφ_efz, hφ.2]
    have hre2 := congrArg Complex.re hmul2
    have him2 := congrArg Complex.im hmul2
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.one_re, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero, mul_one,
      Complex.mul_im, Complex.add_im, Complex.one_im, Complex.I_im, one_mul, zero_add]
      at hre2 him2
    have hγ_eq_s : γ = s := Real.exp_injective hre2.symm
    rw [hγ_eq_s] at him2
    have hr_eq_s : r = s :=
      mul_left_cancel₀ (Real.exp_ne_zero s) him2
    rw [mem_singleton_iff, hφf_eq_r, hfx₀_eq_s, hr_eq_s]

/-- Intermediate step of Lemma 3.6 and Theorem 3.10: for a natural Banach function algebra `A`
on `X` with `A.choquetBoundary = Set.univ` and a multiplicative spectral function `φ : A → ℂ`,
if either `Continuous φ` or `(1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0}`, then
`φ g = A.toContinuousMap g (associatedPoint A hA hφ)` for every `g ∈ nonnegCone A`. -/
theorem apply_eq_eval_of_mem_nonnegCone (A : BanachFunctionAlgebra X) (hA : A.IsNatural)
    (hch : A.choquetBoundary = Set.univ) {φ : A → ℂ}
    (hφ : NormedAlgebra.IsMultiplicativeSpectral φ)
    (hcase : Continuous φ ∨ (1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0})
    {g : A} (hg : g ∈ nonnegCone A) :
    φ g = A.toContinuousMap g (associatedPoint A hA hφ) := by
  set x₀ := associatedPoint A hA hφ
  rcases hcase with hcont | hnot_span
  · let gn : ℕ → A := fun n ↦ g + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • (1 : A)
    have hgn_apply : ∀ (n : ℕ) (x : X),
        A.toContinuousMap (gn n) x =
          (((A.toContinuousMap g x).re + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
      intro n x
      apply Complex.ext
      · simp [gn]
      · simp only [gn, map_add, map_smul, map_one, ContinuousMap.add_apply,
          ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one,
          Complex.add_im, Complex.ofReal_im, (hg x).1, add_zero]
    have hgn_unit : ∀ n : ℕ, IsUnit (gn n) := by
      intro n
      rw [← spectrum.zero_notMem_iff ℂ, spectrum_eq_range A hA]
      rintro ⟨x, hx⟩
      rw [hgn_apply n x] at hx
      have hre := congrArg Complex.re hx
      simp only [Complex.ofReal_re, Complex.zero_re] at hre
      have hnonneg : 0 ≤ (A.toContinuousMap g x).re := (hg x).2
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hφ_gn : ∀ n : ℕ, φ (gn n) = A.toContinuousMap (gn n) x₀ := by
      intro n
      obtain ⟨u, hu⟩ := hgn_unit n
      have hne0 : φ (gn n) ≠ 0 := by
        rw [← hu]
        exact hφ.isMultiplicativeSpectralOn_top.apply_ne_zero (Subgroup.mem_top u)
      rcases apply_eq_zero_or_eval_of_isRealValued A hA hφ (gn n)
        (fun x ↦ by rw [hgn_apply n x]; simp) with h0 | hev
      · exact absurd h0 hne0
      · exact mem_singleton_iff.mp hev
    have hgn_tendsto : Tendsto gn atTop (𝓝 g) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • (1 : A)) atTop (𝓝 0) := by
        have hreal : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hcomp : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
          have h := (Complex.continuous_ofReal.tendsto 0).comp hreal
          simpa [Function.comp_def] using h
        simpa using hcomp.smul_const (1 : A)
      simpa [gn] using tendsto_const_nhds.add h1
    have h_lhs : Tendsto (fun n ↦ φ (gn n)) atTop (𝓝 (φ g)) :=
      (hcont.tendsto g).comp hgn_tendsto
    have h_rhs : Tendsto (fun n ↦ A.toContinuousMap (gn n) x₀) atTop
        (𝓝 (A.toContinuousMap g x₀)) := by
      have hreal : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
        have h := (Complex.continuous_ofReal.tendsto 0).comp hreal
        simpa [Function.comp_def] using h
      have heq : (fun n : ℕ ↦ A.toContinuousMap (gn n) x₀) =
          fun n : ℕ ↦ A.toContinuousMap g x₀ + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
        ext n
        simp [gn]
      rw [heq]
      simpa using tendsto_const_nhds.add hcomp
    have heq_seq : (fun n ↦ φ (gn n)) = fun n ↦ A.toContinuousMap (gn n) x₀ := funext hφ_gn
    rw [heq_seq] at h_lhs
    exact tendsto_nhds_unique h_lhs h_rhs
  · have hker_eq : {f : A | φ f = 0} = (RingHom.ker (A.evalAlgHom x₀) : Set A) := by
      rcases ker_eq_ker_evalAlgHom_or_one_mem_span_ker A hA hch hφ with h1 | ⟨h2, _⟩
      · exact h1
      · exact absurd h2 hnot_span
    rcases apply_eq_zero_or_eval_of_isRealValued A hA hφ g (fun x ↦ (hg x).1) with h0 | hev
    · have hg_mem : g ∈ (RingHom.ker (A.evalAlgHom x₀) : Set A) := by
        rw [← hker_eq]
        exact h0
      rw [SetLike.mem_coe, RingHom.mem_ker, BanachFunctionAlgebra.evalAlgHom_apply] at hg_mem
      exact h0.trans hg_mem.symm
    · exact mem_singleton_iff.mp hev

/-- **Lemma 3.6**: let `A` be a natural Banach function algebra on `X` with
`A.choquetBoundary = Set.univ` and suppose `HasBishopProperty A`. For any multiplicative spectral
function `φ : A → ℂ`, if either `Continuous φ` or `(1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0}`,
then `φ f = A.toContinuousMap f (associatedPoint A hA hφ)` for every `f : A` whose pointwise
complex conjugate belongs to `A`. -/
theorem apply_eq_eval_of_hasConj_mem (A : BanachFunctionAlgebra X) (hA : A.IsNatural)
    (hch : A.choquetBoundary = Set.univ) (hBishop : HasBishopProperty A)
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectral φ)
    (hcase : Continuous φ ∨ (1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0})
    (f : A) (hf_conj : ∃ f_conj : A,
      ∀ x : X, A.toContinuousMap f_conj x = star (A.toContinuousMap f x)) :
    φ f = A.toContinuousMap f (associatedPoint A hA hφ) := by
  set x₀ := associatedPoint A hA hφ
  by_cases hfx₀ : A.toContinuousMap f x₀ = 0
  · have hle := norm_apply_le_eval_associatedPoint A hA hch hφ f
    rw [hfx₀, norm_zero] at hle
    exact (norm_le_zero_iff.mp hle).trans hfx₀.symm
  · obtain ⟨f_conj, hf_conj_spec⟩ := hf_conj
    set c : ℂ := A.toContinuousMap f x₀
    let ftilde : A := c⁻¹ • f
    let ftilde_conj : A := (star c)⁻¹ • f_conj
    have hftilde_x₀ : A.toContinuousMap ftilde x₀ = 1 := by
      simp only [ftilde, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hfx₀
    have hftilde_conj_apply : ∀ x : X,
        A.toContinuousMap ftilde_conj x = star (A.toContinuousMap ftilde x) := by
      intro x
      simp only [ftilde_conj, ftilde, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
        hf_conj_spec x, star_mul', star_inv₀]
    have hprod_nonneg : ftilde * ftilde_conj ∈ nonnegCone A := by
      intro x
      rw [map_mul, ContinuousMap.mul_apply, hftilde_conj_apply x, Complex.star_def,
        Complex.mul_conj]
      exact ⟨by simp, Complex.normSq_nonneg _⟩
    have hprod_x₀ : A.toContinuousMap (ftilde * ftilde_conj) x₀ = 1 := by
      rw [map_mul, ContinuousMap.mul_apply, hftilde_conj_apply x₀, hftilde_x₀, star_one, mul_one]
    have hφ_prod : φ (ftilde * ftilde_conj) = 1 :=
      (apply_eq_eval_of_mem_nonnegCone A hA hch hφ hcase hprod_nonneg).trans hprod_x₀
    have hnorm_ftilde : ‖φ ftilde‖ = 1 := by
      have hle1 : ‖φ ftilde‖ ≤ 1 := by
        have h := norm_apply_le_eval_associatedPoint A hA hch hφ ftilde
        rw [hftilde_x₀, norm_one] at h
        exact h
      have hle2 : ‖φ ftilde_conj‖ ≤ 1 := by
        have h := norm_apply_le_eval_associatedPoint A hA hch hφ ftilde_conj
        rw [hftilde_conj_apply x₀, hftilde_x₀, star_one, norm_one] at h
        exact h
      have hmul_norm : ‖φ ftilde‖ * ‖φ ftilde_conj‖ = 1 := by
        rw [← norm_mul, ← hφ.2 ftilde ftilde_conj, hφ_prod, norm_one]
      nlinarith [norm_nonneg (φ ftilde), norm_nonneg (φ ftilde_conj)]
    have hx₀_ch : x₀ ∈ A.choquetBoundary := by simp [hch]
    obtain ⟨h, hh_peak, hh_src, hfh_peak⟩ := hBishop x₀ hx₀_ch ftilde
      (by rw [hftilde_x₀]; exact one_ne_zero)
    rw [hftilde_x₀, inv_one, one_smul] at hfh_peak
    have hφ_h : φ h = 1 := by
      rcases hh_src with ⟨w, rfl⟩ | hh_nonneg
      · rw [associatedPoint_spec A hA hφ w]
        have hhx₀ : A.toContinuousMap (NormedSpace.exp w) x₀ = 1 := hh_peak.1
        change A.evalAlgHom x₀ (NormedSpace.exp w) = 1 at hhx₀
        rw [evalAlgHom_exp] at hhx₀
        exact hhx₀
      · exact (apply_eq_eval_of_mem_nonnegCone A hA hch hφ hcase hh_nonneg).trans hh_peak.1
    have hnorm_fh : ‖φ (ftilde * h)‖ = 1 := by
      rw [hφ.2 ftilde h, norm_mul, hnorm_ftilde, hφ_h, norm_one, mul_one]
    have hmem_spec : φ (ftilde * h) ∈ Metric.ball (0 : ℂ) 1 ∪ {1} := by
      have h1 : φ (ftilde * h) ∈ spectrum ℂ (ftilde * h) := hφ.1 _
      rw [spectrum_eq_range A hA] at h1
      obtain ⟨y, hy⟩ := h1
      rw [← hy]
      exact hfh_peak.2 y
    have hφ_fh : φ (ftilde * h) = 1 := by
      rcases hmem_spec with hball | hone
      · rw [Metric.mem_ball, dist_zero_right, hnorm_fh] at hball
        linarith
      · exact mem_singleton_iff.mp hone
    have hφ_ftilde : φ ftilde = 1 := by
      rw [hφ.2 ftilde h, hφ_h, mul_one] at hφ_fh
      exact hφ_fh
    have hφ_c : φ (algebraMap ℂ A c) = c := apply_algebraMap_eq A hφ c
    calc φ f = φ (algebraMap ℂ A c * ftilde) := by
          congr 1
          simp only [ftilde, Algebra.smul_def, ← mul_assoc, ← map_mul,
            mul_inv_cancel₀ hfx₀, map_one, one_mul]
      _ = φ (algebraMap ℂ A c) * φ ftilde := hφ.2 _ _
      _ = c * 1 := by rw [hφ_c, hφ_ftilde]
      _ = A.toContinuousMap f x₀ := mul_one c

/-- **Theorem 3.7**: let `A` be a natural Banach function algebra on a compact
Hausdorff space `X` with `A.choquetBoundary = Set.univ` and `φ : A → ℂ` be a multiplicative
spectral function.
1. Either `{f : A | φ f = 0}` is the maximal ideal `RingHom.ker (A.evalAlgHom x₀)` or
   `1 = ∑ i, g i` for finitely many `g i` with `φ (g i) = 0`.
2. If `A` has the Bishop property and either `(1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0}` or
   `Continuous φ`, then `φ f = A.toContinuousMap f x₀` for all `f : A` with `overline{f} ∈ A`. -/
theorem theorem_main1 (A : BanachFunctionAlgebra X) (hA : A.IsNatural)
    (hch : A.choquetBoundary = Set.univ) {φ : A → ℂ}
    (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) :
    ({f : A | φ f = 0} = (RingHom.ker (A.evalAlgHom (associatedPoint A hA hφ)) : Set A) ∨
      ((1 : A) ∈ Submodule.span ℂ {f : A | φ f = 0} ∧
        ∃ (n : ℕ) (g : Fin n → A), (∀ i, φ (g i) = 0) ∧ ∑ i, g i = 1)) ∧
    (HasBishopProperty A →
      ((1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0} ∨ Continuous φ) →
      ∀ f : A, (∃ f_conj : A,
        ∀ x : X, A.toContinuousMap f_conj x = star (A.toContinuousMap f x)) →
      φ f = A.toContinuousMap f (associatedPoint A hA hφ)) := by
  refine ⟨ker_eq_ker_evalAlgHom_or_one_mem_span_ker A hA hch hφ, fun hBishop hcase f hf_conj ↦ ?_⟩
  exact apply_eq_eval_of_hasConj_mem A hA hch hBishop hφ hcase.symm f hf_conj

/-- **Corollary 3.9**: let `A` be a natural uniform algebra on a compact Hausdorff space `X`
with `A.choquetBoundary = Set.univ`, `G : Subgroup Aˣ` a subgroup containing `Set.range exp`,
and `φ : A → ℂ` a function satisfying `NormedAlgebra.IsMultiplicativeSpectralOn G φ`.
Then `φ` extends on `G` to a character `ψ : A →ₐ[ℂ] ℂ`. -/
theorem IsUniformAlgebra.exists_algHom_extends_of_isMultiplicativeSpectralOn
    (A : BanachFunctionAlgebra X) (hA : A.IsNatural) (hUnif : A.IsUniformAlgebra)
    (hch : A.choquetBoundary = Set.univ) (G : Subgroup Aˣ)
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectralOn G φ) :
    ∃ ψ : A →ₐ[ℂ] ℂ, ∀ u ∈ G, φ u = ψ u := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let expUnit : A → Aˣ := fun a ↦ (NormedSpace.isUnit_exp a).unit
  have coe_expUnit : ∀ a : A, ((expUnit a : Aˣ) : A) = NormedSpace.exp a := fun _ ↦ rfl
  obtain ⟨ψ, ⟨hψ_eq, _⟩⟩ := NormedAlgebra.maouche_exists_algHom_on_subgroup hG hφ
  obtain ⟨x₀, hx₀⟩ := hA ψ
  have hφ_exp : ∀ a : A, φ (NormedSpace.exp a) = Complex.exp (A.toContinuousMap a x₀) := by
    intro a
    rw [NormedAlgebra.IsMultiplicativeSpectralOn.apply_exp_eq hG hφ a, ← Complex.exp_eq_exp_ℂ]
    have hchoose : (NormedAlgebra.maouche_exists_algHom_on_subgroup hG hφ).choose = ψ :=
      ((NormedAlgebra.maouche_exists_algHom_on_subgroup hG hφ).choose_spec.2 ψ hψ_eq).symm
    rw [hchoose, hx₀]
  have expUnit_mem_G : ∀ a : A, expUnit a ∈ G := by
    intro a
    obtain ⟨u, hu, hu_val⟩ := hG ⟨a, rfl⟩
    have hueq : u = expUnit a := Units.ext hu_val
    rwa [← hueq]
  have hnorm_le_G : ∀ u ∈ G, ‖φ u‖ ≤ ‖A.toContinuousMap u x₀‖ := by
    intro u hu
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hx₀_ch : x₀ ∈ A.choquetBoundary := by simp [hch]
    have heq := norm_eval_eq_sInf_norm_mul_peaking_exp A hx₀_ch (u : A)
    have hlt : sInf {r : ℝ | ∃ h ∈ A.uniformClosure.peakingFunctionsAt x₀ ∩
        Set.range (NormedSpace.exp : A.uniformClosure → A.uniformClosure),
          r = ‖A.toContinuousMap (u : A) * A.uniformClosure.toContinuousMap h‖} <
        ‖A.toContinuousMap (u : A) x₀‖ + ε := by
      rw [← heq]
      linarith
    have hS_ne : {r : ℝ | ∃ h ∈ A.uniformClosure.peakingFunctionsAt x₀ ∩
        Set.range (NormedSpace.exp : A.uniformClosure → A.uniformClosure),
          r = ‖A.toContinuousMap (u : A) * A.uniformClosure.toContinuousMap h‖}.Nonempty :=
      ⟨‖A.toContinuousMap (u : A) * A.uniformClosure.toContinuousMap 1‖, 1,
        ⟨⟨by simp, fun _ ↦ Or.inr (by simp)⟩, ⟨0, by simp⟩⟩, rfl⟩
    obtain ⟨r, ⟨h, ⟨hh_peak, ⟨w, rfl⟩⟩, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    have hw_mem : (w.val : C(X, ℂ)) ∈ A.carrier := by
      have hcl : (w.val : C(X, ℂ)) ∈ closure (A.carrier : Set C(X, ℂ)) := w.val.2
      rw [Metric.mem_closure_iff] at hcl
      have hseq : ∀ n : ℕ, ∃ a : A.carrier, dist (a : C(X, ℂ)) (w.val : C(X, ℂ)) <
          1 / ((n : ℝ) + 1) := by
        intro n
        obtain ⟨y, hy_mem, hy_dist⟩ := hcl (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨⟨y, hy_mem⟩, by simpa [dist_comm] using hy_dist⟩
      choose seq hseq_dist using hseq
      have hcauchy : CauchySeq (fun n ↦ (⟨seq n⟩ : A)) := by
        rw [Metric.cauchySeq_iff]
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        rw [dist_eq_norm, hUnif]
        have hsub : A.toContinuousMap (⟨seq m⟩ - ⟨seq n⟩) =
            (seq m : C(X, ℂ)) - (seq n : C(X, ℂ)) := rfl
        rw [hsub]
        have hm1 := hseq_dist m
        have hn1 := hseq_dist n
        rw [dist_eq_norm] at hm1 hn1
        have hm_lt : 1 / ((m : ℝ) + 1) < δ / 2 := by
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          have hmN : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
          have h2N : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
          nlinarith
        have hn_lt : 1 / ((n : ℝ) + 1) < δ / 2 := by
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          have hnN : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
          have h2N : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
          nlinarith
        calc ‖(seq m : C(X, ℂ)) - (seq n : C(X, ℂ))‖
            = ‖((seq m : C(X, ℂ)) - (w.val : C(X, ℂ))) -
                ((seq n : C(X, ℂ)) - (w.val : C(X, ℂ)))‖ := by
              congr 1; abel
          _ ≤ ‖(seq m : C(X, ℂ)) - (w.val : C(X, ℂ))‖ +
                ‖(seq n : C(X, ℂ)) - (w.val : C(X, ℂ))‖ :=
              norm_sub_le _ _
          _ < 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add hm1 hn1
          _ < δ / 2 + δ / 2 := add_lt_add hm_lt hn_lt
          _ = δ := add_halves δ
      obtain ⟨lim, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hlim_eq : (lim.val : C(X, ℂ)) = (w.val : C(X, ℂ)) := by
        refine tendsto_nhds_unique (f := fun n ↦ (seq n : C(X, ℂ))) (l := atTop) ?_ ?_
        · rw [Metric.tendsto_nhds] at hlim ⊢
          intro δ hδ
          filter_upwards [hlim δ hδ] with n hn
          rw [dist_eq_norm, hUnif] at hn
          rw [dist_eq_norm]
          exact hn
        · rw [Metric.tendsto_nhds]
          intro δ hδ
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
          filter_upwards [eventually_ge_atTop N] with n hn
          refine (hseq_dist n).trans ?_
          rw [div_lt_iff₀ (by positivity)]
          have hnN : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
          have h1N : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
          nlinarith
      rw [← hlim_eq]
      exact lim.val.2
    let wA : A := ⟨⟨(w.val : C(X, ℂ)), hw_mem⟩⟩
    have hφ_wA : φ (NormedSpace.exp wA) = 1 := by
      rw [hφ_exp wA]
      have hhx₀ : A.uniformClosure.toContinuousMap (NormedSpace.exp w) x₀ = 1 := hh_peak.1
      change A.uniformClosure.evalAlgHom x₀ (NormedSpace.exp w) = 1 at hhx₀
      rw [evalAlgHom_exp] at hhx₀
      exact hhx₀
    have hmul_mem : φ (u * expUnit wA) ∈ spectrum ℂ ((u * expUnit wA : Aˣ) : A) :=
      hφ.1 (u * expUnit wA) (G.mul_mem hu (expUnit_mem_G wA))
    rw [spectrum_eq_range A hA] at hmul_mem
    obtain ⟨y, hy⟩ := hmul_mem
    have hφ_mul : φ (u * expUnit wA) = φ u := by
      have h1 := hφ.2 u hu (expUnit wA) (expUnit_mem_G wA)
      rw [coe_expUnit, hφ_wA, mul_one] at h1
      exact h1
    have hle_y : ‖φ u‖ ≤
        ‖(A.toContinuousMap (u : A) * A.uniformClosure.toContinuousMap (NormedSpace.exp w)) y‖ := by
      rw [← hφ_mul, ← hy]
      simp only [Units.val_mul, coe_expUnit, map_mul, ContinuousMap.mul_apply]
      have heq_y : A.toContinuousMap (NormedSpace.exp wA) y =
          A.uniformClosure.toContinuousMap (NormedSpace.exp w) y := by
        change A.evalAlgHom y (NormedSpace.exp wA) =
          A.uniformClosure.evalAlgHom y (NormedSpace.exp w)
        rw [evalAlgHom_exp, evalAlgHom_exp]
        rfl
      rw [heq_y]
    exact (hle_y.trans (ContinuousMap.norm_coe_le_norm _ y)).trans hr_lt.le
  have hnorm_eq_G : ∀ u ∈ G, ‖φ u‖ = ‖A.toContinuousMap u x₀‖ := by
    intro u hu
    have h1 := hnorm_le_G u hu
    have h2 := hnorm_le_G u⁻¹ (G.inv_mem hu)
    have hmul_φ : φ u * φ (u⁻¹ : Aˣ) = 1 := by
      have hm := hφ.2 u hu u⁻¹ (G.inv_mem hu)
      rw [mul_inv_cancel, Units.val_one, hφ.apply_one] at hm
      exact hm.symm
    have hmul_x₀ : A.toContinuousMap u x₀ * A.toContinuousMap (u⁻¹ : Aˣ) x₀ = 1 := by
      rw [← ContinuousMap.mul_apply, ← map_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, map_one, ContinuousMap.one_apply]
    have hφu_ne : φ u ≠ 0 := left_ne_zero_of_mul_eq_one hmul_φ
    have hinv_φ : ‖φ (u⁻¹ : Aˣ)‖ = (‖φ u‖)⁻¹ := by
      have h := congrArg norm hmul_φ
      rw [norm_mul, norm_one] at h
      exact eq_inv_of_mul_eq_one_right h
    have hinv_x₀ : ‖A.toContinuousMap (u⁻¹ : Aˣ) x₀‖ = (‖A.toContinuousMap u x₀‖)⁻¹ := by
      have h := congrArg norm hmul_x₀
      rw [norm_mul, norm_one] at h
      exact eq_inv_of_mul_eq_one_right h
    rw [hinv_φ, hinv_x₀] at h2
    have hge : ‖A.toContinuousMap u x₀‖ ≤ ‖φ u‖ := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < ‖φ u‖ := norm_pos_iff.mpr hφu_ne
      have hinv_lt : (‖A.toContinuousMap u x₀‖)⁻¹ < (‖φ u‖)⁻¹ :=
        inv_strictAnti₀ hpos hlt
      linarith
    exact le_antisymm h1 hge
  refine ⟨ψ, fun u hu ↦ ?_⟩
  rw [hx₀ u]
  have hux₀_ne : A.toContinuousMap u x₀ ≠ 0 := by
    intro h0
    have hnorm := hnorm_eq_G u hu
    rw [h0, norm_zero, norm_eq_zero] at hnorm
    exact hφ.apply_ne_zero hu hnorm
  set c : ℂ := A.toContinuousMap u x₀
  let f : A := c⁻¹ • (u : A)
  have hfx₀ : A.toContinuousMap f x₀ = 1 := by
    simp only [f, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hux₀_ne
  have hfx₀_ne : A.toContinuousMap f x₀ ≠ 0 := by rw [hfx₀]; exact one_ne_zero
  have hx₀_ch : x₀ ∈ A.choquetBoundary := by simp [hch]
  obtain ⟨h, ⟨hh_peak, ⟨w, rfl⟩⟩, hfh_peak⟩ :=
    BanachFunctionAlgebra.IsUniformAlgebra.exists_peaking_exp_mul_peaking
      A hUnif hx₀_ch f hfx₀_ne
  simp only [hfx₀, inv_one, one_smul] at hfh_peak
  let c_unit : Aˣ := expUnit (Complex.log c⁻¹ • (1 : A))
  have hc_unit_val : (c_unit : A) = algebraMap ℂ A c⁻¹ := by
    rw [coe_expUnit, exp_smul_one_eq_algebraMap, Complex.exp_log (inv_ne_zero hux₀_ne)]
  have hc_unit_mem : c_unit ∈ G := expUnit_mem_G _
  let fh_unit : Aˣ := c_unit * u * expUnit w
  have hfh_unit_mem : fh_unit ∈ G :=
    G.mul_mem (G.mul_mem hc_unit_mem hu) (expUnit_mem_G w)
  have hfh_unit_val : (fh_unit : A) = f * NormedSpace.exp w := by
    simp only [fh_unit, f, Units.val_mul, hc_unit_val, coe_expUnit, Algebra.smul_def]
  have hφ_c_unit : φ c_unit = c⁻¹ := by
    rw [coe_expUnit, hφ_exp]
    simp only [map_smul, map_one, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, Complex.exp_log (inv_ne_zero hux₀_ne)]
  have hφ_w : φ (expUnit w) = 1 := by
    rw [coe_expUnit, hφ_exp]
    have hhx₀ : A.toContinuousMap (NormedSpace.exp w) x₀ = 1 := hh_peak.1
    change A.evalAlgHom x₀ (NormedSpace.exp w) = 1 at hhx₀
    rw [evalAlgHom_exp] at hhx₀
    exact hhx₀
  have hnorm_fh : ‖φ fh_unit‖ = 1 := by
    rw [hnorm_eq_G fh_unit hfh_unit_mem, hfh_unit_val, hfh_peak.1, norm_one]
  have hmem_spec : φ fh_unit ∈ Metric.ball (0 : ℂ) 1 ∪ {1} := by
    have h1 : φ fh_unit ∈ spectrum ℂ (fh_unit : A) := hφ.1 fh_unit hfh_unit_mem
    rw [spectrum_eq_range A hA, hfh_unit_val] at h1
    obtain ⟨y, hy⟩ := h1
    rw [hfh_unit_val, ← hy]
    exact hfh_peak.2 y
  have hφ_fh : φ fh_unit = 1 := by
    rcases hmem_spec with hball | hone
    · rw [Metric.mem_ball, dist_zero_right, hnorm_fh] at hball
      linarith
    · exact mem_singleton_iff.mp hone
  have hmul_fh : φ fh_unit = c⁻¹ * φ u * 1 := by
    have hm1 := hφ.2 (c_unit * u) (G.mul_mem hc_unit_mem hu) (expUnit w) (expUnit_mem_G w)
    have hm2 := hφ.2 c_unit hc_unit_mem u hu
    rw [hm1, hm2, hφ_c_unit, hφ_w]
  rw [hφ_fh, mul_one] at hmul_fh
  exact mul_left_cancel₀ (inv_ne_zero hux₀_ne) (hmul_fh.symm.trans (inv_mul_cancel₀ hux₀_ne).symm)

end Lem3_3AndThm3_7AndCor3_9

end Papers.arxiv_2605_04575
