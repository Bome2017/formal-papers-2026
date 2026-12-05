module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Baixiang Wu, Jun Xian, "Stable
   phase retrieval from short-time linear canonical transforms of signals in Gaussian
   shift-invariant spaces", arXiv:2605.07842, https://arxiv.org/abs/2605.07842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07842.LocalStability

import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Phase-Propagation Global Stability for STLCT Phase Retrieval

This module formalizes the unit-phase perturbation inequality (Lemma 4.4 / Appendix A.3) and the
anchor-chain global phase-retrieval stability theorem under Condition `(P)` (Theorem 4.2 and
Remark 4.3) from Section 4 of `arXiv:2605.07842`.

## Main declarations

* `norm_unitPhase_sub_le`
* `global_stability_stlct`, `global_stability_gabor`

## Source correspondence

Corresponds to Section 4 and
Appendix A.3 of `stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real InnerProductSpace ComplexConjugate MatrixGroups

namespace Papers.arxiv_2605_07842

/-- **Unit-phase perturbation inequality (Lemma 4.4, Appendix A.3)**:
for nonzero `z₁, z₂ ∈ ℂ`, `‖z₁ / ‖z₁‖ - z₂ / ‖z₂‖‖ ≤ 2 * ‖z₁ - z₂‖ / ‖z₁‖`. -/
theorem norm_unitPhase_sub_le {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    ‖z₁ / (‖z₁‖ : ℂ) - z₂ / (‖z₂‖ : ℂ)‖ ≤ 2 * ‖z₁ - z₂‖ / ‖z₁‖ := by
  have hn₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
  have hn₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
  have hscale :
      ‖z₁‖ * ‖z₁ / (‖z₁‖ : ℂ) - z₂ / (‖z₂‖ : ℂ)‖ =
        ‖z₁ - (‖z₁‖ : ℂ) * (z₂ / (‖z₂‖ : ℂ))‖ := by
    have hmul : (‖z₁‖ : ℂ) * (z₁ / (‖z₁‖ : ℂ) - z₂ / (‖z₂‖ : ℂ)) =
        z₁ - (‖z₁‖ : ℂ) * (z₂ / (‖z₂‖ : ℂ)) := by
      rw [mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn₁.ne')]
    rw [← hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn₁.le]
  have hsplit :
      z₁ - (‖z₁‖ : ℂ) * (z₂ / (‖z₂‖ : ℂ)) =
        (z₁ - z₂) + (((‖z₂‖ - ‖z₁‖ : ℝ) : ℂ) * (z₂ / (‖z₂‖ : ℂ))) := by
    have hn₂C : (‖z₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₂.ne'
    push_cast; field_simp [hn₂C]; ring
  have hu₂ : ‖z₂ / (‖z₂‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn₂.le, div_self hn₂.ne']
  have hbound : ‖z₁ - (‖z₁‖ : ℂ) * (z₂ / (‖z₂‖ : ℂ))‖ ≤ 2 * ‖z₁ - z₂‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hu₂, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    linarith [abs_norm_sub_norm_le z₁ z₂]
  rw [le_div_iff₀ hn₁, mul_comm]
  exact hscale.trans_le hbound

private lemma anchor_cover_Icc {J : ℕ} (hJ : 2 ≤ J) {p : Fin J → ℝ} (hp : StrictMono p)
    {t : ℝ} (ht : t ∈ Set.Icc (p ⟨0, by omega⟩ - maxAnchorGap p)
      (p ⟨J - 1, by omega⟩ + maxAnchorGap p)) :
    ∃ j : Fin J, |t - p j| ≤ maxAnchorGap p := by
  let r := maxAnchorGap p
  have hr : 0 < r := maxAnchorGap_pos hJ hp
  by_cases hle0 : t ≤ p ⟨0, by omega⟩
  · refine ⟨⟨0, by omega⟩, abs_le.mpr ⟨by linarith [ht.1], by linarith⟩⟩
  · push Not at hle0
    by_cases hge_last : p ⟨J - 1, by omega⟩ ≤ t
    · refine ⟨⟨J - 1, by omega⟩, abs_le.mpr ⟨by linarith, by linarith [ht.2]⟩⟩
    · push Not at hge_last
      let S : Finset (Fin J) := Finset.univ.filter (fun j : Fin J ↦ p j ≤ t)
      have h0S : (⟨0, by omega⟩ : Fin J) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle0.le⟩
      let j := S.max' ⟨⟨0, by omega⟩, h0S⟩
      have hj_le : p j ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
      have hj_lt_last : j.1 < J - 1 := by
        by_contra hge
        have hj_bound : j.1 < J := j.2
        have hval : j.1 = J - 1 := by omega
        have heq : j = ⟨J - 1, by omega⟩ := Fin.ext hval
        rw [heq] at hj_le
        linarith
      have hnext_gt : t < p ⟨j.1 + 1, by omega⟩ := by
        by_contra hle_next
        push Not at hle_next
        have hmem : (⟨j.1 + 1, by omega⟩ : Fin J) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_next⟩
        have hmax := Finset.le_max' S ⟨j.1 + 1, by omega⟩ hmem
        simp only [Fin.le_def] at hmax
        omega
      have hgap := sub_le_maxAnchorGap hJ p j.1 (by omega)
      exact ⟨j, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **Global Stability of STLCT Phase Retrieval under Condition `(P)` (Theorem 4.2)**:
for `f ∈ V_β^∞(φ)` satisfying Condition `(P)` at `p_0 < ⋯ < p_{J-1}` with lower bound `γ > 0`,
`r := maxAnchorGap p`, `I := [p_0 - r, p_{J-1} + r]`, and every `g ∈ V_β^∞(φ)`,
`min_{τ ∈ 𝕋} ‖f - τ g‖_{L^∞(I)} ≤ (16 √2 / 3) ⌈J / 2⌉ exp(r² / (4 σ²)) C(σ, β) *
  (max {1, ‖f‖_{L^∞(I)} + ‖g‖_{L^∞(I)}} / min {γ, γ²}) ‖|S_{φ̌}^A f|² - |S_{φ̌}^A g|²‖_{β/2, ∞}`.
-/
theorem global_stability_stlct {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g)
    {J : ℕ} {p : Fin J → ℝ} {γ : ℝ} (hP : SatisfiesConditionP f p γ) :
    let r := maxAnchorGap p
    let I := Set.Icc (p ⟨0, by have := (satisfiesConditionP_iff.mp hP).1; omega⟩ - r)
      (p ⟨J - 1, by have := (satisfiesConditionP_iff.mp hP).1; omega⟩ + r)
    phaseDistOn I f g ≤
      (16 * Real.sqrt 2 / 3) * (⌈(J : ℝ) / 2⌉ : ℝ) * Real.exp (r ^ 2 / (4 * σ ^ 2)) *
        stabilityConst σ β *
        (max 1 (linftyNormOn I f + linftyNormOn I g) / min γ (γ ^ 2)) *
        mixedNorm (β / 2) (stlctSqDiff A σ f g) := by
  intro r I
  obtain ⟨hJ, hp_mono, hγ, hf_anchor⟩ := satisfiesConditionP_iff.mp hP
  have hr : 0 < r := maxAnchorGap_pos hJ hp_mono
  have hf_cont := continuous_of_memShiftInvariantInfty hσ hβ hf
  have hg_cont := continuous_of_memShiftInvariantInfty hσ hβ hg
  let Δ : ℝ := mixedNorm (β / 2) (stlctSqDiff A σ f g)
  let B : ℝ := Real.sqrt 2 * stabilityConst σ β * Δ
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (stabilityConst_nonneg hσ hβ))
      (mixedNorm_stlctSqDiff_nonneg hb hσ hβ (β / 2) hf hg)
  let sNat : ℕ := (J + 1) / 2
  have hsNat_ge1 : 1 ≤ sNat := by dsimp only [sNat]; omega
  have hceil_eq : (⌈(J : ℝ) / 2⌉ : ℝ) = (sNat : ℝ) := by
    have hceq : ⌈(J : ℝ) / 2⌉ = (sNat : ℤ) := by
      refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
      · have h1 : 2 * (sNat : ℕ) - 2 < J := by dsimp only [sNat]; omega
        have h1r : (2 : ℝ) * (sNat : ℝ) - 2 < (J : ℝ) := by
          have : (2 * sNat : ℝ) < (J : ℝ) + 2 := by exact_mod_cast (by omega : 2 * sNat < J + 2)
          linarith
        push_cast; linarith
      · have h2 : J ≤ 2 * sNat := by dsimp only [sNat]; omega
        have h2r : (J : ℝ) ≤ 2 * (sNat : ℝ) := by exact_mod_cast h2
        push_cast; linarith
    rw [hceq, Int.cast_natCast]
  let M : ℝ := max 1 (linftyNormOn I f + linftyNormOn I g)
  let mγ : ℝ := min γ (γ ^ 2)
  have hmγ_pos : 0 < mγ := lt_min hγ (sq_pos_of_pos hγ)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hexp_ge1 : 1 ≤ Real.exp (r ^ 2 / (4 * σ ^ 2)) :=
    Real.one_le_exp (by positivity)
  have hs_ge1 : (1 : ℝ) ≤ (sNat : ℝ) := by exact_mod_cast hsNat_ge1
  by_cases hcase : B ≤ γ ^ 2 / 2
  · have hg_anchor (j : Fin J) : γ / 2 ≤ ‖g (p j)‖ := by
      have hfj := hf_anchor j
      have hsq := abs_norm_sq_sub_le hb hσ hβ hf hg (p j)
      have hdiff : |‖f (p j)‖ - ‖g (p j)‖| ≤ γ / 2 := by
        have hprod : |‖f (p j)‖ - ‖g (p j)‖| * ‖f (p j)‖ ≤ |‖f (p j)‖ ^ 2 - ‖g (p j)‖ ^ 2| := by
          have h1 : |‖f (p j)‖ ^ 2 - ‖g (p j)‖ ^ 2| =
              |‖f (p j)‖ - ‖g (p j)‖| * (‖f (p j)‖ + ‖g (p j)‖) := by
            rw [← abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), ← abs_mul,
              show (‖f (p j)‖ - ‖g (p j)‖) * (‖f (p j)‖ + ‖g (p j)‖) =
                ‖f (p j)‖ ^ 2 - ‖g (p j)‖ ^ 2 by ring]
          rw [h1]
          exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (g (p j))]) (abs_nonneg _)
        have hle_B : |‖f (p j)‖ - ‖g (p j)‖| * γ ≤ B :=
          (mul_le_mul_of_nonneg_left hfj (abs_nonneg _)).trans (hprod.trans hsq)
        have hB2 : B ≤ (γ / 2) * γ := by linarith
        nlinarith
      linarith [(abs_sub_le_iff.mp hdiff).1]
    let sIdx : Fin J := ⟨(J - 1) / 2, by omega⟩
    have hf_ne (j : Fin J) : f (p j) ≠ 0 :=
      norm_ne_zero_iff.mp (hγ.trans_le (hf_anchor j)).ne'
    have hg_ne (j : Fin J) : g (p j) ≠ 0 :=
      norm_ne_zero_iff.mp ((half_pos hγ).trans_le (hg_anchor j)).ne'
    let τs : ℂ := star (g (p sIdx)) * (‖f (p sIdx)‖ : ℂ) /
      ((‖g (p sIdx)‖ : ℂ) * star (f (p sIdx)))
    have hτs_norm : ‖τs‖ = 1 := by
      dsimp only [τs]
      have hfpos : 0 < ‖f (p sIdx)‖ := hγ.trans_le (hf_anchor sIdx)
      have hgpos : 0 < ‖g (p sIdx)‖ := (half_pos hγ).trans_le (hg_anchor sIdx)
      rw [norm_div, norm_mul, norm_mul, norm_star, norm_star, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hfpos.le, Real.norm_of_nonneg hgpos.le,
        mul_comm ‖g (p sIdx)‖ ‖f (p sIdx)‖, div_self (mul_pos hfpos hgpos).ne']
    let δ_phase (j k : Fin J) : ℝ :=
      ‖star (f (p k)) / (‖f (p k)‖ : ℂ) -
        (star (f (p j)) / star (g (p j))) * (star (g (p k)) / (‖g (p k)‖ : ℂ))‖
    have hδ_diag (j : Fin J) : δ_phase j j ≤ 4 * B / (3 * γ ^ 2) := by
      dsimp only [δ_phase]
      have hfpos : 0 < ‖f (p j)‖ := hγ.trans_le (hf_anchor j)
      have hgpos : 0 < ‖g (p j)‖ := (half_pos hγ).trans_le (hg_anchor j)
      have hgj_st : star (g (p j)) ≠ 0 := star_ne_zero.mpr (hg_ne j)
      have hsimp :
          star (f (p j)) / (‖f (p j)‖ : ℂ) -
              (star (f (p j)) / star (g (p j))) * (star (g (p j)) / (‖g (p j)‖ : ℂ)) =
            star (f (p j)) * (((‖f (p j)‖ : ℂ)⁻¹) - ((‖g (p j)‖ : ℂ)⁻¹)) := by
        field_simp [hgj_st]
      rw [hsimp, norm_mul, norm_star, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        inv_sub_inv hfpos.ne' hgpos.ne', abs_div, abs_of_pos (mul_pos hfpos hgpos)]
      have hdiv : ‖f (p j)‖ * (|‖g (p j)‖ - ‖f (p j)‖| / (‖f (p j)‖ * ‖g (p j)‖)) =
          |‖f (p j)‖ - ‖g (p j)‖| / ‖g (p j)‖ := by
        rw [abs_sub_comm]; field_simp [hfpos.ne', hgpos.ne']
      rw [hdiv]
      have hdiff_sq :
          |‖f (p j)‖ - ‖g (p j)‖| =
            |‖f (p j)‖ ^ 2 - ‖g (p j)‖ ^ 2| / (‖f (p j)‖ + ‖g (p j)‖) := by
        rw [eq_div_iff (add_pos hfpos hgpos).ne',
          ← abs_of_pos (add_pos hfpos hgpos), ← abs_mul,
          show (‖f (p j)‖ - ‖g (p j)‖) * (‖f (p j)‖ + ‖g (p j)‖) =
            ‖f (p j)‖ ^ 2 - ‖g (p j)‖ ^ 2 by ring]
      rw [hdiff_sq, div_div]
      have hden_ge : 3 * γ ^ 2 / 4 ≤ (‖f (p j)‖ + ‖g (p j)‖) * ‖g (p j)‖ := by
        have hsum_ge : 3 * γ / 2 ≤ ‖f (p j)‖ + ‖g (p j)‖ := by
          linarith [hf_anchor j, hg_anchor j]
        calc 3 * γ ^ 2 / 4 = (3 * γ / 2) * (γ / 2) := by ring
          _ ≤ (‖f (p j)‖ + ‖g (p j)‖) * ‖g (p j)‖ :=
              mul_le_mul hsum_ge (hg_anchor j) (by positivity) (by positivity)
      calc |‖f (p j)‖ ^ 2 - ‖g (p j)‖ ^ 2| / ((‖f (p j)‖ + ‖g (p j)‖) * ‖g (p j)‖)
          ≤ B / (3 * γ ^ 2 / 4) :=
            div_le_div₀ hB_nonneg (abs_norm_sq_sub_le hb hσ hβ hf hg (p j))
              (by positivity) hden_ge
        _ = 4 * B / (3 * γ ^ 2) := by ring
    have hδ_step_adj (j : Fin J) (a b : Fin J) (hab : |p a - p b| ≤ r) :
        δ_phase j a ≤
          2 * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ ^ 2 + δ_phase j b := by
      dsimp only [δ_phase]
      have hfa_pos : 0 < ‖f (p a)‖ := hγ.trans_le (hf_anchor a)
      have hfb_pos : 0 < ‖f (p b)‖ := hγ.trans_le (hf_anchor b)
      have hga_pos : 0 < ‖g (p a)‖ := (half_pos hγ).trans_le (hg_anchor a)
      have hgb_pos : 0 < ‖g (p b)‖ := (half_pos hγ).trans_le (hg_anchor b)
      let uf : ℂ := (star (f (p a)) * f (p b)) / (‖star (f (p a)) * f (p b)‖ : ℂ)
      let ug : ℂ := (star (g (p a)) * g (p b)) / (‖star (g (p a)) * g (p b)‖ : ℂ)
      have huf_eq : uf * (star (f (p b)) / (‖f (p b)‖ : ℂ)) =
          star (f (p a)) / (‖f (p a)‖ : ℂ) := by
        dsimp only [uf]
        rw [norm_mul, norm_star, Complex.ofReal_mul]
        have hfb_conj : f (p b) * star (f (p b)) = (‖f (p b)‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, mul_comm, Complex.conj_mul']
        have h1 : (‖f (p a)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfa_pos.ne'
        have h2 : (‖f (p b)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfb_pos.ne'
        calc star (f (p a)) * f (p b) / ((‖f (p a)‖ : ℂ) * (‖f (p b)‖ : ℂ)) *
              (star (f (p b)) / (‖f (p b)‖ : ℂ))
            = star (f (p a)) * (f (p b) * star (f (p b))) /
                ((‖f (p a)‖ : ℂ) * (‖f (p b)‖ : ℂ) ^ 2) := by ring
          _ = star (f (p a)) / (‖f (p a)‖ : ℂ) := by
              rw [hfb_conj]; field_simp [h1, h2]
      have hug_eq : ug * ((star (f (p j)) / star (g (p j))) * (star (g (p b)) / (‖g (p b)‖ : ℂ))) =
          (star (f (p j)) / star (g (p j))) * (star (g (p a)) / (‖g (p a)‖ : ℂ)) := by
        dsimp only [ug]
        rw [norm_mul, norm_star, Complex.ofReal_mul]
        have hgb_conj : g (p b) * star (g (p b)) = (‖g (p b)‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, mul_comm, Complex.conj_mul']
        have h1 : (‖g (p a)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hga_pos.ne'
        have h2 : (‖g (p b)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgb_pos.ne'
        have h3 : star (g (p j)) ≠ 0 := star_ne_zero.mpr (hg_ne j)
        calc star (g (p a)) * g (p b) / ((‖g (p a)‖ : ℂ) * (‖g (p b)‖ : ℂ)) *
              (star (f (p j)) / star (g (p j)) * (star (g (p b)) / (‖g (p b)‖ : ℂ)))
            = (star (f (p j)) / star (g (p j))) *
                (star (g (p a)) * (g (p b) * star (g (p b))) /
                  ((‖g (p a)‖ : ℂ) * (‖g (p b)‖ : ℂ) ^ 2)) := by ring
          _ = _ := by rw [hgb_conj]; field_simp [h1, h2, h3]
      have hug_norm : ‖ug‖ = 1 := by
        dsimp only [ug]
        have hnz : 0 < ‖star (g (p a)) * g (p b)‖ := by
          rw [norm_mul, norm_star]; exact mul_pos hga_pos hgb_pos
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnz.le, div_self hnz.ne']
      have hfb_unit : ‖star (f (p b)) / (‖f (p b)‖ : ℂ)‖ = 1 := by
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hfb_pos.le,
          div_self hfb_pos.ne']
      rw [← huf_eq, ← hug_eq]
      have hsplit :
          uf * (star (f (p b)) / (‖f (p b)‖ : ℂ)) -
              ug * (star (f (p j)) / star (g (p j)) * (star (g (p b)) / (‖g (p b)‖ : ℂ))) =
            (uf - ug) * (star (f (p b)) / (‖f (p b)‖ : ℂ)) +
              ug * (star (f (p b)) / (‖f (p b)‖ : ℂ) -
                star (f (p j)) / star (g (p j)) * (star (g (p b)) / (‖g (p b)‖ : ℂ))) := by ring
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hfb_unit, mul_one, norm_mul, hug_norm, one_mul]
      refine add_le_add_left ?_ _
      have hlem := norm_unitPhase_sub_le
        (mul_ne_zero (star_ne_zero.mpr (hf_ne a)) (hf_ne b))
        (mul_ne_zero (star_ne_zero.mpr (hg_ne a)) (hg_ne b))
      have htp_eq :
          ‖star (f (p a)) * f (p b) - star (g (p a)) * g (p b)‖ =
            ‖tensorProd f (p a - p b) (p a) - tensorProd g (p a - p b) (p a)‖ := by
        congr 1
        simp only [tensorProd_apply, sub_sub_cancel, mul_comm]
      have htp_le :
          ‖tensorProd f (p a - p b) (p a) - tensorProd g (p a - p b) (p a)‖ ≤
            B * Real.exp (r ^ 2 / (4 * σ ^ 2)) := by
        have h1 := norm_tensorProd_sub_le hb hσ hβ hf hg (p a - p b) (p a)
        have hexp_le :
            Real.exp ((p a - p b) ^ 2 / (4 * σ ^ 2)) ≤ Real.exp (r ^ 2 / (4 * σ ^ 2)) := by
          rw [Real.exp_le_exp]
          have hsq : (p a - p b) ^ 2 ≤ r ^ 2 := by
            rw [← sq_abs (p a - p b)]
            exact pow_le_pow_left₀ (abs_nonneg _) hab 2
          exact div_le_div_of_nonneg_right hsq (by positivity)
        calc ‖tensorProd f (p a - p b) (p a) - tensorProd g (p a - p b) (p a)‖
            ≤ Real.exp ((p a - p b) ^ 2 / (4 * σ ^ 2)) * B := by
              refine h1.trans_eq ?_; dsimp only [B, Δ]; ring
          _ ≤ Real.exp (r ^ 2 / (4 * σ ^ 2)) * B :=
              mul_le_mul_of_nonneg_right hexp_le hB_nonneg
          _ = B * Real.exp (r ^ 2 / (4 * σ ^ 2)) := mul_comm _ _
      have hden_ge : γ ^ 2 ≤ ‖star (f (p a)) * f (p b)‖ := by
        rw [norm_mul, norm_star]
        calc γ ^ 2 = γ * γ := sq γ
          _ ≤ ‖f (p a)‖ * ‖f (p b)‖ :=
              mul_le_mul (hf_anchor a) (hf_anchor b) hγ.le (norm_nonneg _)
      calc ‖uf - ug‖
          ≤ 2 * ‖star (f (p a)) * f (p b) - star (g (p a)) * g (p b)‖ /
              ‖star (f (p a)) * f (p b)‖ := hlem
        _ ≤ 2 * (B * Real.exp (r ^ 2 / (4 * σ ^ 2))) / γ ^ 2 :=
            div_le_div₀ (by positivity) (by rw [htp_eq]; linarith) (sq_pos_of_pos hγ) hden_ge
        _ = 2 * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ ^ 2 := by ring
    have hδ_chain : ∀ (d : ℕ) (j k : Fin J), Int.natAbs ((k.1 : ℤ) - (j.1 : ℤ)) = d →
        δ_phase j k ≤
          (d : ℝ) * (2 * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ ^ 2) + 4 * B / (3 * γ ^ 2) := by
      intro d
      induction d with
      | zero =>
        intro j k hd
        have hjk : j = k := Fin.ext (by omega)
        subst hjk
        simpa using hδ_diag j
      | succ d ih =>
        intro j k hd
        rcases lt_or_gt_of_ne (show k.1 ≠ j.1 by omega) with hlt | hgt
        · let k' : Fin J := ⟨k.1 + 1, by omega⟩
          have hgap : |p k - p k'| ≤ r := by
            have hle : p k < p k' := hp_mono (by simp [k', Fin.lt_def])
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hle)]
            exact sub_le_maxAnchorGap hJ p k.1 (by omega)
          have hstep := hδ_step_adj j k k' hgap
          have hih := ih j k' (by dsimp only [k']; omega)
          push_cast; linarith
        · let k' : Fin J := ⟨k.1 - 1, by omega⟩
          have hgap : |p k - p k'| ≤ r := by
            have hle : p k' < p k := hp_mono (by dsimp only [k']; simp [Fin.lt_def]; omega)
            rw [abs_of_pos (sub_pos.mpr hle)]
            have hk_eq : k = ⟨k'.1 + 1, by dsimp only [k']; omega⟩ :=
              Fin.ext (by dsimp only [k']; omega)
            rw [hk_eq]
            exact sub_le_maxAnchorGap hJ p k'.1 (by dsimp only [k']; omega)
          have hstep := hδ_step_adj j k k' hgap
          have hih := ih j k' (by dsimp only [k']; omega)
          push_cast; linarith
    have hpt_bound : ∀ t ∈ I,
        ‖f t - τs * g t‖ ≤
          ((2 * (sNat : ℝ) * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ ^ 2 +
            4 * B / (3 * γ ^ 2)) * linftyNormOn I f +
            2 * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ) := by
      intro t ht
      obtain ⟨j, htj⟩ := anchor_cover_Icc hJ hp_mono ht
      let ξ : ℝ := t - p j
      have ht_eq : t = p j + ξ := by dsimp only [ξ]; ring
      have hξ_abs : |ξ| ≤ r := htj
      have hfs_pos : 0 < ‖f (p sIdx)‖ := hγ.trans_le (hf_anchor sIdx)
      have hgs_pos : 0 < ‖g (p sIdx)‖ := (half_pos hγ).trans_le (hg_anchor sIdx)
      have hgj_pos : 0 < ‖g (p j)‖ := (half_pos hγ).trans_le (hg_anchor j)
      have hunit_fs : ‖star (f (p sIdx)) / (‖f (p sIdx)‖ : ℂ)‖ = 1 := by
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hfs_pos.le,
          div_self hfs_pos.ne']
      have hmul_id :
          (star (f (p sIdx)) / (‖f (p sIdx)‖ : ℂ)) * (f (p j + ξ) - τs * g (p j + ξ)) =
            (star (f (p sIdx)) / (‖f (p sIdx)‖ : ℂ) -
                (star (f (p j)) / star (g (p j))) * (star (g (p sIdx)) / (‖g (p sIdx)‖ : ℂ))) *
              f (p j + ξ) +
              (star (g (p sIdx)) / ((‖g (p sIdx)‖ : ℂ) * star (g (p j)))) *
                (tensorProd f (-ξ) (p j) - tensorProd g (-ξ) (p j)) := by
        dsimp only [τs]
        rw [tensorProd_apply, tensorProd_apply, sub_neg_eq_add]
        have h1 : star (f (p sIdx)) ≠ 0 := star_ne_zero.mpr (hf_ne sIdx)
        have h2 : (‖f (p sIdx)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfs_pos.ne'
        have h3 : (‖g (p sIdx)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgs_pos.ne'
        have h4 : star (g (p j)) ≠ 0 := star_ne_zero.mpr (hg_ne j)
        field_simp [h1, h2, h3, h4]; ring
      have hstep1 :
          ‖f (p j + ξ) - τs * g (p j + ξ)‖ ≤
            δ_phase j sIdx * linftyNormOn I f +
              (2 / γ) * Real.exp (r ^ 2 / (4 * σ ^ 2)) * B := by
        rw [← one_mul ‖f (p j + ξ) - τs * g (p j + ξ)‖, ← hunit_fs, ← norm_mul, hmul_id]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have hfx_le : ‖f (p j + ξ)‖ ≤ linftyNormOn I f := by
          have hab : p ⟨0, by omega⟩ - r < p ⟨J - 1, by omega⟩ + r := by
            have h0lt : p ⟨0, by omega⟩ < p ⟨J - 1, by omega⟩ :=
              hp_mono (by simp [Fin.lt_def]; omega)
            linarith
          change ‖f (p j + ξ)‖ ≤
            linftyNormOn (Set.Icc (p ⟨0, by omega⟩ - r) (p ⟨J - 1, by omega⟩ + r)) f
          exact norm_le_linftyNormOn_Icc hab hf_cont (ht_eq ▸ ht)
        have hfac_le :
            ‖star (g (p sIdx)) / ((‖g (p sIdx)‖ : ℂ) * star (g (p j)))‖ ≤ 2 / γ := by
          rw [norm_div, norm_mul, norm_star, norm_star, Complex.norm_real,
            Real.norm_of_nonneg hgs_pos.le, div_mul_eq_div_div, div_self hgs_pos.ne']
          calc 1 / ‖g (p j)‖ ≤ 1 / (γ / 2) :=
                one_div_le_one_div_of_le (half_pos hγ) (hg_anchor j)
            _ = 2 / γ := by ring
        have htp_le :
            ‖tensorProd f (-ξ) (p j) - tensorProd g (-ξ) (p j)‖ ≤
              Real.exp (r ^ 2 / (4 * σ ^ 2)) * B := by
          have h1 := norm_tensorProd_sub_le hb hσ hβ hf hg (-ξ) (p j)
          have hexp_le : Real.exp ((-ξ) ^ 2 / (4 * σ ^ 2)) ≤ Real.exp (r ^ 2 / (4 * σ ^ 2)) := by
            rw [neg_sq, Real.exp_le_exp]
            have hsq : ξ ^ 2 ≤ r ^ 2 := by
              rw [← sq_abs ξ]; exact pow_le_pow_left₀ (abs_nonneg ξ) hξ_abs 2
            exact div_le_div_of_nonneg_right hsq (by positivity)
          calc ‖tensorProd f (-ξ) (p j) - tensorProd g (-ξ) (p j)‖
              ≤ Real.exp ((-ξ) ^ 2 / (4 * σ ^ 2)) * B := by
                refine h1.trans_eq ?_; dsimp only [B, Δ]; ring
            _ ≤ Real.exp (r ^ 2 / (4 * σ ^ 2)) * B :=
                mul_le_mul_of_nonneg_right hexp_le hB_nonneg
        exact add_le_add
          (mul_le_mul_of_nonneg_left hfx_le (norm_nonneg _))
          ((mul_le_mul hfac_le htp_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have hdist_idx : Int.natAbs ((sIdx.1 : ℤ) - (j.1 : ℤ)) ≤ sNat := by
        have hj_lt : j.1 < J := j.2
        dsimp only [sIdx, sNat]
        omega
      have hδ_le :
          δ_phase j sIdx ≤
            2 * (sNat : ℝ) * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ ^ 2 +
              4 * B / (3 * γ ^ 2) := by
        have hch := hδ_chain _ j sIdx rfl
        have hd_le :
            ((Int.natAbs ((sIdx.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℝ) ≤ (sNat : ℝ) := by
          exact_mod_cast hdist_idx
        have hstep_nn : 0 ≤ 2 * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ ^ 2 := by positivity
        have hmul_le := mul_le_mul_of_nonneg_right hd_le hstep_nn
        have hring : (sNat : ℝ) * (2 * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ ^ 2) =
            2 * (sNat : ℝ) * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ ^ 2 := by ring
        linarith
      rw [ht_eq]
      calc ‖f (p j + ξ) - τs * g (p j + ξ)‖
          ≤ δ_phase j sIdx * linftyNormOn I f +
              (2 / γ) * Real.exp (r ^ 2 / (4 * σ ^ 2)) * B := hstep1
        _ ≤ (2 * (sNat : ℝ) * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ ^ 2 +
              4 * B / (3 * γ ^ 2)) * linftyNormOn I f +
              2 * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ := by
            have := mul_le_mul_of_nonneg_right hδ_le (linftyNormOn_nonneg I f)
            linarith [show (2 / γ) * Real.exp (r ^ 2 / (4 * σ ^ 2)) * B =
              2 * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ by ring]
    have hcase1_bound :
        phaseDistOn I f g ≤
          (2 * (sNat : ℝ) * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ ^ 2 +
            4 * B / (3 * γ ^ 2)) * linftyNormOn I f +
            2 * B * Real.exp (r ^ 2 / (4 * σ ^ 2)) / γ :=
      (phaseDistOn_le_of_norm_eq_one I f g hτs_norm).trans
        (linftyNormOn_le_of_forall_le measurableSet_Icc (by
          have := linftyNormOn_nonneg I f; positivity) hpt_bound)
    refine hcase1_bound.trans ?_
    rw [hceil_eq]
    have hf_le_M : linftyNormOn I f ≤ M :=
      (le_add_of_nonneg_right (linftyNormOn_nonneg I g)).trans (le_max_right 1 _)
    have hinv_γ2 : (γ ^ 2)⁻¹ ≤ mγ⁻¹ := inv_anti₀ hmγ_pos (min_le_right γ (γ ^ 2))
    have hinv_γ1 : γ⁻¹ ≤ mγ⁻¹ := inv_anti₀ hmγ_pos (min_le_left γ (γ ^ 2))
    let E : ℝ := Real.exp (r ^ 2 / (4 * σ ^ 2))
    have hE_pos : 0 < E := Real.exp_pos _
    have hM_nn : 0 ≤ M := by linarith [hM_ge1]
    have hmγ_inv_nn : 0 ≤ mγ⁻¹ := inv_nonneg.mpr hmγ_pos.le
    have ht1 :
        2 * (sNat : ℝ) * B * E / γ ^ 2 * linftyNormOn I f ≤
          2 * (sNat : ℝ) * E * B * (M / mγ) := by
      rw [div_eq_mul_inv (2 * (sNat : ℝ) * B * E), div_eq_mul_inv M]
      calc 2 * (sNat : ℝ) * B * E * (γ ^ 2)⁻¹ * linftyNormOn I f
          = (2 * (sNat : ℝ) * E * B) * ((γ ^ 2)⁻¹ * linftyNormOn I f) := by ring
        _ ≤ (2 * (sNat : ℝ) * E * B) * (mγ⁻¹ * M) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hinv_γ2 hf_le_M (linftyNormOn_nonneg I f) hmγ_inv_nn)
              (by positivity)
        _ = 2 * (sNat : ℝ) * E * B * (M * mγ⁻¹) := by ring
    have ht2 :
        4 * B / (3 * γ ^ 2) * linftyNormOn I f ≤
          (4 / 3) * (sNat : ℝ) * E * B * (M / mγ) := by
      have hse : 1 ≤ (sNat : ℝ) * E := one_le_mul_of_one_le_of_one_le hs_ge1 hexp_ge1
      calc 4 * B / (3 * γ ^ 2) * linftyNormOn I f
          = ((4 / 3) * B) * ((γ ^ 2)⁻¹ * linftyNormOn I f) := by ring
        _ ≤ ((4 / 3) * (sNat : ℝ) * E * B) * (mγ⁻¹ * M) :=
            mul_le_mul
              (by nlinarith [mul_le_mul_of_nonneg_right hse hB_nonneg])
              (mul_le_mul hinv_γ2 hf_le_M (linftyNormOn_nonneg I f) hmγ_inv_nn)
              (mul_nonneg (inv_nonneg.mpr (sq_pos_of_pos hγ).le) (linftyNormOn_nonneg I f))
              (by positivity)
        _ = (4 / 3) * (sNat : ℝ) * E * B * (M / mγ) := by rw [div_eq_mul_inv]; ring
    have ht3 :
        2 * B * E / γ ≤ 2 * (sNat : ℝ) * E * B * (M / mγ) := by
      have hsM : 1 ≤ (sNat : ℝ) * M := one_le_mul_of_one_le_of_one_le hs_ge1 hM_ge1
      calc 2 * B * E / γ
          = (2 * E * B) * (1 * γ⁻¹) := by ring
        _ ≤ (2 * E * B) * (((sNat : ℝ) * M) * mγ⁻¹) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsM hinv_γ1 (inv_nonneg.mpr hγ.le) (mul_nonneg (by positivity) hM_nn))
              (by positivity)
        _ = 2 * (sNat : ℝ) * E * B * (M / mγ) := by rw [div_eq_mul_inv]; ring
    calc (2 * (sNat : ℝ) * B * E / γ ^ 2 + 4 * B / (3 * γ ^ 2)) * linftyNormOn I f +
          2 * B * E / γ
        = 2 * (sNat : ℝ) * B * E / γ ^ 2 * linftyNormOn I f +
            4 * B / (3 * γ ^ 2) * linftyNormOn I f + 2 * B * E / γ := by ring
      _ ≤ 2 * (sNat : ℝ) * E * B * (M / mγ) +
            (4 / 3) * (sNat : ℝ) * E * B * (M / mγ) +
            2 * (sNat : ℝ) * E * B * (M / mγ) := add_le_add (add_le_add ht1 ht2) ht3
      _ = (16 * Real.sqrt 2 / 3) * (sNat : ℝ) * E * stabilityConst σ β * (M / mγ) * Δ := by
          dsimp only [B]; ring
  · push Not at hcase
    obtain ⟨Mf, hMf⟩ := (isCompact_Icc.image hf_cont.norm).bddAbove
    obtain ⟨Mg, hMg⟩ := (isCompact_Icc.image hg_cont.norm).bddAbove
    have hf_fin : eLpNormEssSup f (volume.restrict I) < ⊤ :=
      eLpNormEssSup_restrict_lt_top_of_bdd measurableSet_Icc fun t ht ↦ hMf ⟨t, ht, rfl⟩
    have hg_fin : eLpNormEssSup (fun t ↦ -g t) (volume.restrict I) < ⊤ :=
      eLpNormEssSup_restrict_lt_top_of_bdd measurableSet_Icc fun t ht ↦ by
        rw [norm_neg]; exact hMg ⟨t, ht, rfl⟩
    have hg_eq : linftyNormOn I (fun t ↦ -g t) = linftyNormOn I g := by
      simp only [linftyNormOn_def]
      congr 1
      exact le_antisymm
        (eLpNormEssSup_mono_eNorm_ae (Eventually.of_forall fun t ↦ by simp))
        (eLpNormEssSup_mono_eNorm_ae (Eventually.of_forall fun t ↦ by simp))
    have htri1 :
        phaseDistOn I f g ≤ linftyNormOn I f + linftyNormOn I g := by
      refine (phaseDistOn_le_of_norm_eq_one I f g (τ := 1) norm_one).trans ?_
      have heq : (fun t ↦ f t - (1 : ℂ) * g t) = fun t ↦ f t + (-g t) := by
        ext t; simp [sub_eq_add_neg]
      rw [heq]
      exact (linftyNormOn_add_le hf_fin hg_fin).trans_eq (by rw [hg_eq])
    have h1_lt : 1 ≤ 2 * B / γ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hγ)]
      linarith
    have hsum_le_M : linftyNormOn I f + linftyNormOn I g ≤ M := le_max_right 1 _
    have hinv_γ2 : (γ ^ 2)⁻¹ ≤ mγ⁻¹ := inv_anti₀ hmγ_pos (min_le_right γ (γ ^ 2))
    have hM_nn : 0 ≤ M := by linarith [hM_ge1]
    rw [hceil_eq]
    calc phaseDistOn I f g
        ≤ linftyNormOn I f + linftyNormOn I g := htri1
      _ ≤ (2 * B / γ ^ 2) * M := by
          calc linftyNormOn I f + linftyNormOn I g
              = 1 * (linftyNormOn I f + linftyNormOn I g) := (one_mul _).symm
            _ ≤ (2 * B / γ ^ 2) * M :=
                mul_le_mul h1_lt hsum_le_M
                  (add_nonneg (linftyNormOn_nonneg I f) (linftyNormOn_nonneg I g))
                  (by positivity)
      _ = 2 * B * (M * (γ ^ 2)⁻¹) := by ring
      _ ≤ ((16 / 3) * (sNat : ℝ) * Real.exp (r ^ 2 / (4 * σ ^ 2)) * B) * (M * mγ⁻¹) := by
          have hfac : 2 ≤ (16 / 3) * (sNat : ℝ) * Real.exp (r ^ 2 / (4 * σ ^ 2)) := by
            have hse : 1 ≤ (sNat : ℝ) * Real.exp (r ^ 2 / (4 * σ ^ 2)) :=
              one_le_mul_of_one_le_of_one_le hs_ge1 hexp_ge1
            linarith
          exact mul_le_mul
            (by nlinarith)
            (mul_le_mul_of_nonneg_left hinv_γ2 hM_nn)
            (mul_nonneg hM_nn (inv_nonneg.mpr (sq_pos_of_pos hγ).le))
            (by positivity)
      _ = (16 * Real.sqrt 2 / 3) * (sNat : ℝ) * Real.exp (r ^ 2 / (4 * σ ^ 2)) *
            stabilityConst σ β * (M / mγ) * Δ := by
          dsimp only [B]; rw [div_eq_mul_inv M]; ring

/-- Gabor STFT specialization of Theorem 4.2 (`A = Matrix.SpecialLinearGroup.fourierMatrix`,
Remark 4.3). -/
theorem global_stability_gabor {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g)
    {J : ℕ} {p : Fin J → ℝ} {γ : ℝ} (hP : SatisfiesConditionP f p γ) :
    let r := maxAnchorGap p
    let I := Set.Icc (p ⟨0, by have := (satisfiesConditionP_iff.mp hP).1; omega⟩ - r)
      (p ⟨J - 1, by have := (satisfiesConditionP_iff.mp hP).1; omega⟩ + r)
    phaseDistOn I f g ≤
      (16 * Real.sqrt 2 / 3) * (⌈(J : ℝ) / 2⌉ : ℝ) * Real.exp (r ^ 2 / (4 * σ ^ 2)) *
        stabilityConst σ β *
        (max 1 (linftyNormOn I f + linftyNormOn I g) / min γ (γ ^ 2)) *
        mixedNorm (β / 2)
          (fun x s ↦ ‖Gabor.stftFun (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) f x s‖ ^ 2 -
            ‖Gabor.stftFun (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) g x s‖ ^ 2) := by
  have hb : (0 : ℝ) < Matrix.SpecialLinearGroup.fourierMatrix 0 1 := by simp
  have h := global_stability_stlct hb hσ hβ hf hg hP
  have hfn : stlctSqDiff Matrix.SpecialLinearGroup.fourierMatrix σ f g =
      fun x s ↦ ‖Gabor.stftFun (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) f x s‖ ^ 2 -
        ‖Gabor.stftFun (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) g x s‖ ^ 2 := by
    funext x s
    rw [stlctSqDiff_apply, chirpMod_fourierMatrix, stlct_gabor_norm, stlct_gabor_norm]
  rwa [hfn] at h

end Papers.arxiv_2605_07842
